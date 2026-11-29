import Mathlib
import VanishingSums.Defs
import VanishingSums.Search

/-!
# M3, lemma T4 (`research/vanishing-sums/m3-design.md`, Section 3)

`msortD` sorts by key and drops duplicate keys. Proved (for `l.length ≤ 2 ^ 64`, the number of
merge rounds `msortD` runs; the merge fuel `2 * l.length + 1` is always enough):
sorted strictly by key, every output element is an input element, every input key survives.
-/

namespace VanishingSums.Search

/-- Strictly sorted by key. -/
abbrev SK (l : List (Nat × List Nat)) : Prop :=
  List.Pairwise (fun a b : Nat × List Nat => a.1 < b.1) l

theorem mergeD_spec : ∀ (f : Nat) (xs ys : List (Nat × List Nat)),
    xs.length + ys.length ≤ f → SK xs → SK ys →
    SK (mergeD f xs ys) ∧ (∀ e ∈ mergeD f xs ys, e ∈ xs ∨ e ∈ ys) ∧
    (∀ e, (e ∈ xs ∨ e ∈ ys) → ∃ e' ∈ mergeD f xs ys, e'.1 = e.1) ∧
    (mergeD f xs ys).length ≤ xs.length + ys.length := by
  intro f
  induction f with
  | zero =>
    intro xs ys hl _ _
    have hx : xs = [] := List.length_eq_zero_iff.1 (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.1 (by omega)
    subst hx; subst hy
    simp [mergeD]
  | succ f ih =>
    intro xs ys hl hxs hys
    rcases xs with _ | ⟨x, xs⟩
    · simp only [mergeD]
      refine ⟨hys, fun e he => Or.inr he, fun e he => ?_, by simp⟩
      rcases he with he | he
      · simp at he
      · exact ⟨e, he, rfl⟩
    rcases ys with _ | ⟨y, ys⟩
    · simp only [mergeD]
      refine ⟨hxs, fun e he => Or.inl he, fun e he => ?_, by simp⟩
      rcases he with he | he
      · exact ⟨e, he, rfl⟩
      · simp at he
    obtain ⟨hxa, hxs'⟩ := List.pairwise_cons.1 hxs
    obtain ⟨hya, hys'⟩ := List.pairwise_cons.1 hys
    simp only [List.length_cons] at hl
    by_cases h1 : x.1 < y.1
    · rw [mergeD, if_pos h1]
      obtain ⟨s, m, k, n⟩ := ih xs (y :: ys) (by simp; omega) hxs' hys
      refine ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, s⟩, fun e he => ?_, fun e he => ?_, ?_⟩
      · rcases m b hb with hb | hb
        · exact hxa b hb
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact h1
          · exact lt_trans h1 (hya b hb)
      · rcases List.mem_cons.1 he with rfl | he
        · exact Or.inl (List.mem_cons_self ..)
        · rcases m e he with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases he with he | he
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨e, List.mem_cons_self .., rfl⟩
          · obtain ⟨e', h, q⟩ := k e (Or.inl he)
            exact ⟨e', List.mem_cons_of_mem _ h, q⟩
        · obtain ⟨e', h, q⟩ := k e (Or.inr he)
          exact ⟨e', List.mem_cons_of_mem _ h, q⟩
      · simp only [List.length_cons] at n ⊢; omega
    · by_cases h2 : y.1 < x.1
      · rw [mergeD, if_neg h1, if_pos h2]
        obtain ⟨s, m, k, n⟩ := ih (x :: xs) ys (by simp; omega) hxs hys'
        refine ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, s⟩, fun e he => ?_, fun e he => ?_, ?_⟩
        · rcases m b hb with hb | hb
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact h2
            · exact lt_trans h2 (hxa b hb)
          · exact hya b hb
        · rcases List.mem_cons.1 he with rfl | he
          · exact Or.inr (List.mem_cons_self ..)
          · rcases m e he with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)
        · rcases he with he | he
          · obtain ⟨e', h, q⟩ := k e (Or.inl he)
            exact ⟨e', List.mem_cons_of_mem _ h, q⟩
          · rcases List.mem_cons.1 he with rfl | he
            · exact ⟨e, List.mem_cons_self .., rfl⟩
            · obtain ⟨e', h, q⟩ := k e (Or.inr he)
              exact ⟨e', List.mem_cons_of_mem _ h, q⟩
        · simp only [List.length_cons] at n ⊢; omega
      · have h3 : x.1 = y.1 := by omega
        rw [mergeD, if_neg h1, if_neg h2]
        obtain ⟨s, m, k, n⟩ := ih xs ys (by omega) hxs' hys'
        refine ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, s⟩, fun e he => ?_, fun e he => ?_, ?_⟩
        · rcases m b hb with hb | hb
          · exact hxa b hb
          · rw [h3]; exact hya b hb
        · rcases List.mem_cons.1 he with rfl | he
          · exact Or.inl (List.mem_cons_self ..)
          · rcases m e he with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr (List.mem_cons_of_mem _ h)
        · rcases he with he | he
          · rcases List.mem_cons.1 he with rfl | he
            · exact ⟨e, List.mem_cons_self .., rfl⟩
            · obtain ⟨e', h, q⟩ := k e (Or.inl he)
              exact ⟨e', List.mem_cons_of_mem _ h, q⟩
          · rcases List.mem_cons.1 he with rfl | he
            · exact ⟨x, List.mem_cons_self .., h3⟩
            · obtain ⟨e', h, q⟩ := k e (Or.inr he)
              exact ⟨e', List.mem_cons_of_mem _ h, q⟩
        · simp only [List.length_cons] at n ⊢; omega

/-- Total length of a list of lists. -/
def totLen (ls : List (List (Nat × List Nat))) : Nat := (ls.map List.length).sum

theorem pairUp_spec (f N : Nat) : ∀ ls : List (List (Nat × List Nat)),
    N ≤ f → totLen ls ≤ N → (∀ s ∈ ls, SK s) →
    (∀ s ∈ pairUp f ls, SK s) ∧ totLen (pairUp f ls) ≤ totLen ls ∧
    (pairUp f ls).length ≤ (ls.length + 1) / 2 ∧
    (∀ e ∈ (pairUp f ls).flatten, e ∈ ls.flatten) ∧
    (∀ e ∈ ls.flatten, ∃ e' ∈ (pairUp f ls).flatten, e'.1 = e.1) := by
  intro ls
  induction ls using pairUp.induct with
  | case1 a b r ih =>
    intro hf hN hs
    simp only [totLen, List.map_cons, List.sum_cons] at hN
    have hr : totLen r ≤ N := by simp only [totLen]; omega
    obtain ⟨s1, t1, l1, m1, k1⟩ := ih hf hr (fun s hs' => hs s (by simp [hs']))
    obtain ⟨ms, mm, mk, ml⟩ := mergeD_spec f a b (by omega) (hs a (by simp)) (hs b (by simp))
    simp only [pairUp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact ms
      · exact s1 s hs'
    · simp only [totLen, List.map_cons, List.sum_cons] at t1 ⊢; omega
    · simp only [List.length_cons] at l1 ⊢; omega
    · intro e he
      simp only [List.flatten_cons, List.mem_append] at he ⊢
      rcases he with he | he
      · rcases mm e he with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (m1 e he))
    · intro e he
      simp only [List.flatten_cons, List.mem_append] at he ⊢
      rcases he with he | he | he
      · obtain ⟨e', h, q⟩ := mk e (Or.inl he)
        exact ⟨e', Or.inl h, q⟩
      · obtain ⟨e', h, q⟩ := mk e (Or.inr he)
        exact ⟨e', Or.inl h, q⟩
      · obtain ⟨e', h, q⟩ := k1 e he
        exact ⟨e', Or.inr h, q⟩
  | case2 r h =>
    intro _ _ hs
    have : pairUp f r = r ∧ r.length ≤ 1 := by
      match r, h with
      | [], _ => exact ⟨rfl, by simp⟩
      | [a], _ => exact ⟨rfl, by simp⟩
      | a :: b :: r, h => exact absurd rfl (h a b r)
    rw [this.1]
    refine ⟨hs, le_rfl, ?_, fun e he => he, fun e he => ⟨e, he, rfl⟩⟩
    omega

theorem msortGo_spec (f N : Nat) : ∀ (n : Nat) (ls : List (List (Nat × List Nat))),
    N ≤ f → totLen ls ≤ N → ls.length ≤ 2 ^ n → (∀ s ∈ ls, SK s) →
    SK (msortGo f n ls) ∧ (∀ e ∈ msortGo f n ls, e ∈ ls.flatten) ∧
    (∀ e ∈ ls.flatten, ∃ e' ∈ msortGo f n ls, e'.1 = e.1) := by
  intro n
  induction n with
  | zero =>
    intro ls _ _ hl hs
    simp only [pow_zero] at hl
    rcases ls with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [msortGo]
    · simp only [msortGo, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ⟨hs a (by simp), fun e he => he, fun e he => ⟨e, he, rfl⟩⟩
    · simp at hl
  | succ n ih =>
    intro ls hf hN hl hs
    rcases ls with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [msortGo]
    · simp only [msortGo, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ⟨hs a (by simp), fun e he => he, fun e he => ⟨e, he, rfl⟩⟩
    · obtain ⟨s1, t1, l1, m1, k1⟩ := pairUp_spec f N (a :: b :: r) hf hN hs
      have hl' : (pairUp f (a :: b :: r)).length ≤ 2 ^ n := by
        rw [pow_succ] at hl; omega
      obtain ⟨s, m, k⟩ := ih _ hf (le_trans t1 hN) hl' s1
      show SK (msortGo f n (pairUp f (a :: b :: r))) ∧ _ ∧ _
      exact ⟨s, fun e he => m1 e (m e he), fun e he => by
        obtain ⟨e', h, q⟩ := k1 e he
        obtain ⟨e'', h', q'⟩ := k e' h
        exact ⟨e'', h', q'.trans q⟩⟩

theorem flatten_singletons (l : List (Nat × List Nat)) : (l.map ([·])).flatten = l := by
  induction l with
  | nil => rfl
  | cons a r ih => simpa using ih

/-- `msortD_spec`: for `l.length ≤ 2 ^ 64`, the output is strictly sorted by key, consists of
elements of `l`, and keeps every key of `l`. -/
theorem msortD_spec (l : List (Nat × List Nat)) (hl : l.length ≤ 2 ^ 64) :
    SK (msortD l) ∧ (∀ e ∈ msortD l, e ∈ l) ∧
    (∀ e ∈ l, ∃ e' ∈ msortD l, e'.1 = e.1) := by
  have htot : totLen (l.map ([·])) = l.length := by
    simp only [totLen, List.map_map]
    induction l with
    | nil => rfl
    | cons a r ih => simp [Function.comp_def] at ih ⊢; omega
  obtain ⟨s, m, k⟩ := msortGo_spec (2 * l.length + 1) l.length 64 (l.map ([·]))
    (by omega) (by omega) (by simpa using hl) (by intro s hs; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hs; simp [SK])
  have hfl : (l.map ([·])).flatten = l := flatten_singletons l
  rw [hfl] at m k
  exact ⟨s, m, k⟩

/-- Key-set form: `x ∈ keys (msortD l) ↔ x ∈ keys l`. -/
theorem msortD_keys (l : List (Nat × List Nat)) (hl : l.length ≤ 2 ^ 64) (x : Nat) :
    x ∈ (msortD l).map (·.1) ↔ x ∈ l.map (·.1) := by
  obtain ⟨_, m, k⟩ := msortD_spec l hl
  simp only [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, m e he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨e', h, q⟩ := k e he
    exact ⟨e', h, q⟩

#print axioms mergeD_spec
#print axioms msortD_spec
#print axioms msortD_keys

end VanishingSums.Search
