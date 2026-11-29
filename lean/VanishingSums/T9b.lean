import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T4

/-!
# M4, item T9b: coverage chunks give key-set equality

`msortD_mem`, `msortD_cover` (no length hypothesis), then `covChunk_iff`, `covers_all`, the form
`weight_step` uses: if the chunks of `ts` (starting at `0`) all pass `covChunk`, then
`k ∈ keys ↔ k ∈ Cw`, and `strictSorted Cw` gives `Nodup`/`Pairwise (<)`.

Cert's chunk representation: `covChunk keys lo hi Cw` with `hi : Option Nat`; the chunks of a
list `ts` of cut points are `chunksOf ts` (defined in Cert, with `inR`).
-/

namespace VanishingSums.Search

/-! ## `msortD` without the length bound -/

theorem mergeD_mem : ∀ (f : Nat) (xs ys : List (Nat × List Nat)),
    (∀ e ∈ mergeD f xs ys, e ∈ xs ∨ e ∈ ys) ∧
    (∀ e, (e ∈ xs ∨ e ∈ ys) → ∃ e' ∈ mergeD f xs ys, e'.1 = e.1) := by
  intro f
  induction f with
  | zero =>
    intro xs ys
    refine ⟨fun e he => ?_, fun e he => ⟨e, ?_, rfl⟩⟩
    · simpa [mergeD] using he
    · simpa [mergeD] using he
  | succ f ih =>
    intro xs ys
    cases xs with
    | nil =>
      have e1 : mergeD (f + 1) [] ys = ys := by simp [mergeD]
      rw [e1]
      exact ⟨fun e he => Or.inr he, fun e he => ⟨e, by
        rcases he with h | h
        · exact absurd h (by simp)
        · exact h, rfl⟩⟩
    | cons x xs =>
      cases ys with
      | nil =>
        have e1 : mergeD (f + 1) (x :: xs) [] = x :: xs := by simp [mergeD]
        rw [e1]
        exact ⟨fun e he => Or.inl he, fun e he => ⟨e, by
          rcases he with h | h
          · exact h
          · exact absurd h (by simp), rfl⟩⟩
      | cons y ys =>
        by_cases h1 : x.1 < y.1
        · have e1 : mergeD (f + 1) (x :: xs) (y :: ys) = x :: mergeD f xs (y :: ys) := by
            simp [mergeD, h1]
          obtain ⟨a, b⟩ := ih xs (y :: ys)
          rw [e1]
          refine ⟨fun e he => ?_, fun e he => ?_⟩
          · rcases List.mem_cons.1 he with rfl | he
            · simp
            · rcases a e he with h | h <;> simp_all
          · rcases he with he | he
            · rcases List.mem_cons.1 he with rfl | he
              · exact ⟨e, by simp, rfl⟩
              · obtain ⟨e', h, q⟩ := b e (Or.inl he); exact ⟨e', List.mem_cons_of_mem _ h, q⟩
            · obtain ⟨e', h, q⟩ := b e (Or.inr he); exact ⟨e', List.mem_cons_of_mem _ h, q⟩
        · by_cases h2 : y.1 < x.1
          · have e1 : mergeD (f + 1) (x :: xs) (y :: ys) = y :: mergeD f (x :: xs) ys := by
              simp [mergeD, h1, h2]
            obtain ⟨a, b⟩ := ih (x :: xs) ys
            rw [e1]
            refine ⟨fun e he => ?_, fun e he => ?_⟩
            · rcases List.mem_cons.1 he with rfl | he
              · simp
              · rcases a e he with h | h <;> simp_all
            · rcases he with he | he
              · obtain ⟨e', h, q⟩ := b e (Or.inl he); exact ⟨e', List.mem_cons_of_mem _ h, q⟩
              · rcases List.mem_cons.1 he with rfl | he
                · exact ⟨e, by simp, rfl⟩
                · obtain ⟨e', h, q⟩ := b e (Or.inr he); exact ⟨e', List.mem_cons_of_mem _ h, q⟩
          · have e1 : mergeD (f + 1) (x :: xs) (y :: ys) = x :: mergeD f xs ys := by
              simp [mergeD, h1, h2]
            have hxy : y.1 = x.1 := by omega
            obtain ⟨a, b⟩ := ih xs ys
            rw [e1]
            refine ⟨fun e he => ?_, fun e he => ?_⟩
            · rcases List.mem_cons.1 he with rfl | he
              · simp
              · rcases a e he with h | h <;> simp_all
            · rcases he with he | he
              · rcases List.mem_cons.1 he with rfl | he
                · exact ⟨e, by simp, rfl⟩
                · obtain ⟨e', h, q⟩ := b e (Or.inl he); exact ⟨e', List.mem_cons_of_mem _ h, q⟩
              · rcases List.mem_cons.1 he with rfl | he
                · exact ⟨x, by simp, hxy.symm⟩
                · obtain ⟨e', h, q⟩ := b e (Or.inr he); exact ⟨e', List.mem_cons_of_mem _ h, q⟩

theorem pairUp_mem (f : Nat) : ∀ ls : List (List (Nat × List Nat)),
    (∀ e ∈ (pairUp f ls).flatten, e ∈ ls.flatten) ∧
    (∀ e ∈ ls.flatten, ∃ e' ∈ (pairUp f ls).flatten, e'.1 = e.1)
  | [] => by simp [pairUp]
  | [a] => ⟨fun e he => he, fun e he => ⟨e, he, rfl⟩⟩
  | a :: b :: r => by
    obtain ⟨m1, m2⟩ := mergeD_mem f a b
    obtain ⟨i1, i2⟩ := pairUp_mem f r
    simp only [pairUp, List.flatten_cons, List.mem_append]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases he with h | h
      · rcases m1 e h with h | h <;> simp [h]
      · exact Or.inr (Or.inr (i1 e h))
    · rcases he with h | h | h
      · obtain ⟨e', h, q⟩ := m2 e (Or.inl h); exact ⟨e', Or.inl h, q⟩
      · obtain ⟨e', h, q⟩ := m2 e (Or.inr h); exact ⟨e', Or.inl h, q⟩
      · obtain ⟨e', h, q⟩ := i2 e h; exact ⟨e', Or.inr h, q⟩

theorem msortGo_mem (f : Nat) : ∀ (n : Nat) (ls : List (List (Nat × List Nat))),
    (∀ e ∈ msortGo f n ls, e ∈ ls.flatten) ∧
    (∀ e ∈ ls.flatten, ∃ e' ∈ msortGo f n ls, e'.1 = e.1)
  | 0, ls => ⟨fun e he => he, fun e he => ⟨e, he, rfl⟩⟩
  | n + 1, [] => ⟨fun e he => he, fun e he => ⟨e, he, rfl⟩⟩
  | n + 1, [x] => ⟨fun e he => List.mem_flatten.2 ⟨x, by simp, he⟩, fun e he => by
      obtain ⟨l, hl, h⟩ := List.mem_flatten.1 he
      have : l = x := by simpa using hl
      subst this
      exact ⟨e, h, rfl⟩⟩
  | n + 1, a :: b :: r => by
    obtain ⟨m1, m2⟩ := msortGo_mem f n (pairUp f (a :: b :: r))
    obtain ⟨p1, p2⟩ := pairUp_mem f (a :: b :: r)
    have : msortGo f (n + 1) (a :: b :: r) = msortGo f n (pairUp f (a :: b :: r)) := rfl
    rw [this]
    refine ⟨fun e he => p1 e (m1 e he), fun e he => ?_⟩
    obtain ⟨e', h, q⟩ := p2 e he
    obtain ⟨e'', h', q'⟩ := m2 e' h
    exact ⟨e'', h', q'.trans q⟩

theorem msortD_mem {l : List (Nat × List Nat)} {e : Nat × List Nat} (h : e ∈ msortD l) :
    e ∈ l := by
  have := (msortGo_mem (2 * l.length + 1) 64 (l.map ([·]))).1 e h
  rwa [flatten_singletons] at this

theorem msortD_cover {l : List (Nat × List Nat)} {e : Nat × List Nat} (h : e ∈ l) :
    ∃ e' ∈ msortD l, e'.1 = e.1 := by
  have := (msortGo_mem (2 * l.length + 1) 64 (l.map ([·]))).2 e (by rwa [flatten_singletons])
  exact this

/-! ## Coverage chunks -/

theorem strictSorted_iff : ∀ l : List Nat, strictSorted l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [strictSorted]
  | [a] => by simp [strictSorted]
  | a :: b :: r => by
    have ih := strictSorted_iff (b :: r)
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, hp⟩
      refine List.pairwise_cons.2 ⟨?_, hp⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact lt_trans h (List.rel_of_pairwise_cons hp hx)
    · intro h
      exact ⟨List.rel_of_pairwise_cons h (by simp), (List.pairwise_cons.1 h).2⟩

theorem strictSorted_nodup {l : List Nat} (h : strictSorted l = true) : l.Nodup :=
  ((strictSorted_iff l).1 h).imp (fun h => Nat.ne_of_lt h)

/-- One chunk: the keys in range are exactly the claimed keys in range. -/
theorem covChunk_iff (keys : List Nat) (lo : Nat) (hi : Option Nat) (Cw : List Nat)
    (h : covChunk keys lo hi Cw = true) (k : Nat) (hk : inR lo hi k = true) :
    k ∈ keys ↔ k ∈ Cw := by
  have h' : (msortD ((keys.filter fun k => lo ≤ k && hi.all (k < ·)).map
      ((·, ([] : List Nat))))).map (·.1) = Cw.filter fun k => lo ≤ k && hi.all (k < ·) := by
    simpa [covChunk] using h
  have hk' : (lo ≤ k && hi.all (k < ·)) = true := hk
  constructor
  · intro hm
    have hmem : (k, ([] : List Nat)) ∈ (keys.filter fun k => lo ≤ k && hi.all (k < ·)).map
        ((·, ([] : List Nat))) :=
      List.mem_map.2 ⟨k, List.mem_filter.2 ⟨hm, hk'⟩, rfl⟩
    obtain ⟨e', he', q⟩ := msortD_cover hmem
    have : e'.1 ∈ Cw.filter fun k => lo ≤ k && hi.all (k < ·) := by
      rw [← h']; exact List.mem_map.2 ⟨e', he', rfl⟩
    rw [q] at this
    exact (List.mem_filter.1 this).1
  · intro hm
    have : k ∈ Cw.filter fun k => lo ≤ k && hi.all (k < ·) := List.mem_filter.2 ⟨hm, hk'⟩
    rw [← h'] at this
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 this
    have := msortD_mem he
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 this
    have hx' := (List.mem_filter.1 hx).1
    rw [← hxe]; exact hx'

/-- No sortedness of `ts` is needed: a bad cut only makes an empty chunk. -/
theorem chunksOf_cover (k : Nat) : ∀ (ts : List Nat) (t : Nat), ts.head? = some t → t ≤ k →
    ∃ c ∈ chunksOf ts, inR c.1 c.2 k = true
  | [], t, h, _ => by simp at h
  | [t'], t, h, hk => by
    have : t' = t := by simpa using h
    subst this
    exact ⟨(t', none), by simp [chunksOf], by simp [inR, hk]⟩
  | t' :: u :: r, t, h, hk => by
    have : t' = t := by simpa using h
    subst this
    by_cases hu : k < u
    · exact ⟨(t', some u), by simp [chunksOf], by simp [inR, hk, hu]⟩
    · obtain ⟨c, hc, hc'⟩ := chunksOf_cover k (u :: r) u rfl (by omega)
      exact ⟨c, by simp [chunksOf, hc], hc'⟩

/-- The form `weight_step` needs: `ts` starts at `0`, every chunk passes `covChunk`; then
`keys` and `Cw` have the same elements, and `Cw` strictly sorted gives `Nodup`. -/
theorem coverage (keys Cw : List Nat) (ts : List Nat) (h0 : ts.head? = some 0)
    (hc : ∀ c ∈ chunksOf ts, covChunk keys c.1 c.2 Cw = true) (k : Nat) :
    k ∈ keys ↔ k ∈ Cw := by
  obtain ⟨c, hcm, hk⟩ := chunksOf_cover k ts 0 h0 (Nat.zero_le _)
  exact covChunk_iff keys c.1 c.2 Cw (hc c hcm) k hk

theorem coverage_full (keys Cw : List Nat) (ts : List Nat) (h0 : ts.head? = some 0)
    (hc : ∀ c ∈ chunksOf ts, covChunk keys c.1 c.2 Cw = true) (hs : strictSorted Cw = true) :
    (∀ k ∈ keys, k ∈ Cw) ∧ (∀ k ∈ Cw, k ∈ keys) ∧ Cw.Pairwise (· < ·) ∧ Cw.Nodup :=
  ⟨fun k hk => (coverage keys Cw ts h0 hc k).1 hk, fun k hk => (coverage keys Cw ts h0 hc k).2 hk,
    (strictSorted_iff Cw).1 hs, strictSorted_nodup hs⟩

/-! ## Bucketed coverage -/

/-- Indexed form of `chunksOf_cover`. -/
theorem chunksOf_cover_idx (k : Nat) : ∀ (ts : List Nat) (t : Nat), ts.head? = some t → t ≤ k →
    ∃ (i : Nat) (c : Nat × Option Nat), (chunksOf ts)[i]? = some c ∧ inR c.1 c.2 k = true
  | [], t, h, _ => by simp at h
  | [t'], t, h, hk => by
    have : t' = t := by simpa using h
    subst this
    exact ⟨0, (t', none), by simp [chunksOf], by simp [inR, hk]⟩
  | t' :: u :: r, t, h, hk => by
    have : t' = t := by simpa using h
    subst this
    by_cases hu : k < u
    · exact ⟨0, (t', some u), by simp [chunksOf], by simp [inR, hk, hu]⟩
    · obtain ⟨i, c, hc, hc'⟩ := chunksOf_cover_idx k (u :: r) u rfl (by omega)
      exact ⟨i + 1, c, by simpa [chunksOf] using hc, hc'⟩

theorem bucketOK_at (keys ts : List Nat) (kb : List (List Nat))
    (h : bucketOK keys ts kb = true) (i : Nat) (c : Nat × Option Nat)
    (hc : (chunksOf ts)[i]? = some c) :
    ∃ b, kb[i]? = some b ∧ covChunk keys c.1 c.2 b = true := by
  unfold bucketOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  have hi : i < (chunksOf ts).length := (List.getElem?_eq_some_iff.1 hc).1
  have hi' : i < kb.length := by omega
  have hcg : (chunksOf ts)[i] = c := (List.getElem?_eq_some_iff.1 hc).2
  refine ⟨kb[i], List.getElem?_eq_getElem hi', ?_⟩
  have hm : (c, kb[i]) ∈ (chunksOf ts).zip kb := by
    have := List.getElem_mem (l := (chunksOf ts).zip kb) (n := i) (by simp [List.length_zip]; omega)
    simpa [List.getElem_zip, hcg] using this
  exact ha _ hm

theorem mem_flatten_flatMap {α β : Type} (Ps : List (List α)) (f : α → List β) (k : β) :
    k ∈ Ps.flatten.flatMap f ↔ ∃ j < Ps.length, k ∈ (Ps.getD j []).flatMap f := by
  simp only [List.mem_flatMap, List.mem_flatten]
  constructor
  · rintro ⟨t, ⟨P, hP, ht⟩, hk⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    exact ⟨j, hj, t, by simpa [List.getD_eq_getElem?_getD, hj] using ht, hk⟩
  · rintro ⟨j, hj, t, ht, hk⟩
    refine ⟨t, ⟨Ps.getD j [], ?_, ht⟩, hk⟩
    simp [List.getD_eq_getElem?_getD, hj]

theorem mem_unionAt (KBs : List (List (List Nat))) (i k : Nat) :
    k ∈ unionAt KBs i ↔ ∃ j < KBs.length, k ∈ (KBs.getD j []).getD i [] := by
  unfold unionAt
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨KB, hKB, hk⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hKB
    exact ⟨j, hj, by simpa [List.getD_eq_getElem?_getD, hj] using hk⟩
  · rintro ⟨j, hj, hk⟩
    refine ⟨KBs.getD j [], ?_, hk⟩
    simp [List.getD_eq_getElem?_getD, hj]

/-- The form `weight_step` uses with bucketed keys: per piece `j` the bucket check `hb`, per
chunk `i` the union check `hc`; then the claimed keys of all pieces are exactly `Cw`. -/
theorem coverage_kb (Ps : List (List TJob)) (KBs : List (List (List Nat))) (Cw ts : List Nat)
    (h0 : ts.head? = some 0) (hlen : KBs.length = Ps.length)
    (hb : ∀ j < Ps.length, bucketOK ((Ps.getD j []).flatMap (·.keys)) ts (KBs.getD j []) = true)
    (hc : ∀ i c, (chunksOf ts)[i]? = some c → covChunk (unionAt KBs i) c.1 c.2 Cw = true)
    (k : Nat) : k ∈ Ps.flatten.flatMap (·.keys) ↔ k ∈ Cw := by
  obtain ⟨i, c, hci, hk⟩ := chunksOf_cover_idx k ts 0 h0 (Nat.zero_le _)
  rw [mem_flatten_flatMap, ← covChunk_iff _ c.1 c.2 Cw (hc i c hci) k hk, mem_unionAt]
  constructor
  · rintro ⟨j, hj, hm⟩
    refine ⟨j, by omega, ?_⟩
    obtain ⟨b, hb1, hb2⟩ := bucketOK_at _ _ _ (hb j hj) i c hci
    have e : (KBs.getD j []).getD i [] = b := by show ((KBs.getD j [])[i]?).getD [] = b; rw [hb1]; rfl
    rw [e]; exact (covChunk_iff _ c.1 c.2 b hb2 k hk).1 hm
  · rintro ⟨j, hj, hm⟩
    have hj' : j < Ps.length := by omega
    refine ⟨j, hj', ?_⟩
    obtain ⟨b, hb1, hb2⟩ := bucketOK_at _ _ _ (hb j hj') i c hci
    have e : (KBs.getD j []).getD i [] = b := by show ((KBs.getD j [])[i]?).getD [] = b; rw [hb1]; rfl
    rw [e] at hm; exact (covChunk_iff _ c.1 c.2 b hb2 k hk).2 hm

#print axioms coverage_kb
#print axioms msortD_mem
#print axioms msortD_cover
#print axioms coverage_full

end VanishingSums.Search
