import Mathlib
import VanishingSums.Defs
import VanishingSums.Search

/-! M3 T6 (part a): completeness and soundness of the generic enumerators `cwr`, `setParts`,
`prodCands`. See m3-design.md Section 3. -/

namespace VanishingSums.Search

/-! ## `cwr` -/

theorem cwr_split (x : Nat) : ∀ m : List Nat, m.Pairwise (· ≤ ·) → (∀ y ∈ m, x ≤ y) →
    ∃ t m', m = List.replicate t x ++ m' ∧ ∀ y ∈ m', x < y
  | [], _, _ => ⟨0, [], by simp, by simp⟩
  | a :: m, hs, hx => by
    rcases (hx a (by simp)).eq_or_lt with h | h
    · obtain ⟨t, m', hm, hm'⟩ := cwr_split x m (List.pairwise_cons.1 hs).2
        (fun y hy => hx y (by simp [hy]))
      exact ⟨t + 1, m', by rw [← h, hm]; simp [List.replicate_succ], hm'⟩
    · refine ⟨0, a :: m, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h
      · exact lt_of_lt_of_le h ((List.pairwise_cons.1 hs).1 y hy)

/-- `cwr elts k` lists every sorted `k`-multiset of `elts` (for sorted `elts`), and only those. -/
theorem mem_cwr : ∀ (elts : List Nat) (k : Nat), elts.Pairwise (· ≤ ·) → ∀ m : List Nat,
    m ∈ cwr elts k ↔ m.length = k ∧ m.Pairwise (· ≤ ·) ∧ ∀ x ∈ m, x ∈ elts
  | [], k, _, m => by
    cases k with
    | zero =>
      simp only [cwr, beq_self_eq_true, ite_true, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -, -⟩; exact List.length_eq_zero_iff.1 h
    | succ k =>
      have h0 : cwr [] (k + 1) = [] := by simp [cwr]
      rw [h0]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hl, -, h⟩
      cases m with
      | nil => simp at hl
      | cons a m => exact absurd (h a (by simp)) (by simp)
  | x :: rest, k, hs, m => by
    have hrest := (List.pairwise_cons.1 hs).2
    have hxr := (List.pairwise_cons.1 hs).1
    cases k with
    | zero =>
      simp only [cwr, beq_self_eq_true, ite_true, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -, -⟩; exact List.length_eq_zero_iff.1 h
    | succ k =>
      simp only [cwr, show ((k + 1 == 0) = false) by simp, Bool.false_eq_true, ite_false,
        List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨t, ht, m', hm', rfl⟩
        obtain ⟨hl, hsm, hm⟩ := (mem_cwr rest (k + 1 - t) hrest m').1 hm'
        refine ⟨by simp [hl]; omega, ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨by simp, hsm, ?_⟩
          intro a ha b hb
          rw [(List.mem_replicate.1 ha).2]
          exact hxr b (hm b hb)
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · rw [(List.mem_replicate.1 hy).2]; simp
          · exact List.mem_cons_of_mem _ (hm y hy)
      · rintro ⟨hl, hsm, hm⟩
        obtain ⟨t, m', rfl, hm'⟩ := cwr_split x m hsm (by
          intro y hy
          rcases List.mem_cons.1 (hm y hy) with rfl | h
          · exact le_rfl
          · exact hxr y h)
        have hlen : t + m'.length = k + 1 := by simpa using hl
        refine ⟨t, by omega, m', ?_, rfl⟩
        rw [mem_cwr rest (k + 1 - t) hrest]
        refine ⟨by omega, (List.pairwise_append.1 hsm).2.1, ?_⟩
        intro y hy
        have := hm y (List.mem_append_right _ hy)
        rcases List.mem_cons.1 this with rfl | h
        · exact absurd (hm' y hy) (lt_irrefl _)
        · exact h

/-! ## `setParts` -/

theorem insEach_ok (x : Nat) : ∀ bs : List (List Nat), (∀ b ∈ bs, b ≠ []) →
    (∀ b ∈ bs, ∀ y ∈ b, x ≤ y) → (∀ b ∈ bs, b.Pairwise (· ≤ ·)) → ∀ cs ∈ insEach x bs,
    cs.flatten.Perm (x :: bs.flatten) ∧ (∀ b ∈ cs, b ≠ []) ∧ (∀ b ∈ cs, b.Pairwise (· ≤ ·))
  | [], _, _, _, cs, hcs => by simp [insEach] at hcs
  | b :: bs, hn, hx, hs, cs, hcs => by
    have hn' : ∀ b ∈ bs, b ≠ [] := fun b' hb' => hn b' (List.mem_cons_of_mem _ hb')
    have hx' : ∀ b ∈ bs, ∀ y ∈ b, x ≤ y := fun b' hb' => hx b' (List.mem_cons_of_mem _ hb')
    have hs' : ∀ b ∈ bs, b.Pairwise (· ≤ ·) := fun b' hb' => hs b' (List.mem_cons_of_mem _ hb')
    simp only [insEach, List.mem_cons, List.mem_map] at hcs
    rcases hcs with rfl | ⟨c, hc, rfl⟩
    · refine ⟨by simp, ?_, ?_⟩
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | h
        · simp
        · exact hn b' (List.mem_cons_of_mem _ h)
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | h
        · exact List.pairwise_cons.2 ⟨hx b (by simp), hs b (by simp)⟩
        · exact hs b' (List.mem_cons_of_mem _ h)
    · obtain ⟨h1, h2, h3⟩ := insEach_ok x bs hn' hx' hs' c hc
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.flatten_cons]
        exact (List.Perm.append_left b h1).trans List.perm_middle
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | h
        · exact hn b' (by simp)
        · exact h2 b' h
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | h
        · exact hs b' (by simp)
        · exact h3 b' h

theorem insEach_complete (x : Nat) : ∀ bs : List (List Nat), ∀ c ∈ bs,
    ∃ cs ∈ insEach x bs, cs.Perm ((x :: c) :: bs.erase c)
  | [], c, hc => by simp at hc
  | b :: bs, c, hc => by
    by_cases h : c = b
    · subst h
      exact ⟨(x :: c) :: bs, by simp [insEach], by simp⟩
    · have hc' : c ∈ bs := by simpa [h] using hc
      obtain ⟨cs, hcs, hp⟩ := insEach_complete x bs c hc'
      refine ⟨b :: cs, ?_, ?_⟩
      · simp only [insEach, List.mem_cons, List.mem_map]
        exact Or.inr ⟨cs, hcs, rfl⟩
      · rw [List.erase_cons_tail (by simpa using Ne.symm h)]
        exact (List.Perm.cons b hp).trans (List.Perm.swap _ _ _)

/-- Every block list produced by `setParts l` (for sorted `l`) consists of nonempty sorted blocks
whose concatenation is a permutation of `l`. -/
theorem setParts_sound : ∀ l : List Nat, l.Pairwise (· ≤ ·) → ∀ bs ∈ setParts l,
    bs.flatten.Perm l ∧ (∀ b ∈ bs, b ≠ []) ∧ (∀ b ∈ bs, b.Pairwise (· ≤ ·))
  | [], _, bs, h => by simp [setParts] at h; subst h; simp
  | x :: xs, hs, bs, h => by
    have hxs := (List.pairwise_cons.1 hs).2
    have hxl := (List.pairwise_cons.1 hs).1
    simp only [setParts, List.mem_flatMap, List.mem_cons] at h
    obtain ⟨cs, hcs, rfl | hb⟩ := h
    · obtain ⟨h1, h2, h3⟩ := setParts_sound xs hxs cs hcs
      refine ⟨by simpa using h1, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | h
        · simp
        · exact h2 b h
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | h
        · simp
        · exact h3 b h
    · obtain ⟨h1, h2, h3⟩ := setParts_sound xs hxs cs hcs
      have hx : ∀ b ∈ cs, ∀ y ∈ b, x ≤ y := fun b hb y hy =>
        hxl y ((h1.mem_iff).1 (List.mem_flatten.2 ⟨b, hb, hy⟩))
      obtain ⟨k1, k2, k3⟩ := insEach_ok x cs h2 hx h3 bs hb
      exact ⟨k1.trans (List.Perm.cons x h1), k2, k3⟩

/-- Every partition of a sorted list `l` into nonempty sorted blocks is listed by `setParts l`, up
to the order of the blocks. -/
theorem setParts_complete : ∀ l : List Nat, l.Pairwise (· ≤ ·) → ∀ bs : List (List Nat),
    bs.flatten.Perm l → (∀ b ∈ bs, b ≠ []) → (∀ b ∈ bs, b.Pairwise (· ≤ ·)) →
    ∃ bs' ∈ setParts l, bs'.Perm bs
  | [], _, bs, hp, hn, _ => by
    refine ⟨[], by simp [setParts], ?_⟩
    have : bs.flatten = [] := List.perm_nil.1 hp
    have hbs : bs = [] := by
      cases bs with
      | nil => rfl
      | cons b bs =>
        exfalso
        have := List.flatten_eq_nil_iff.1 this b (by simp)
        exact hn b (by simp) this
    simp [hbs]
  | x :: xs, hs, bs, hp, hn, hsb => by
    have hxs := (List.pairwise_cons.1 hs).2
    have hxl := (List.pairwise_cons.1 hs).1
    have hxmem : x ∈ bs.flatten := hp.symm.mem_iff.1 (by simp)
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 hxmem
    have hge : ∀ y ∈ b, x ≤ y := fun y hy =>
      by
        have : y ∈ x :: xs := hp.mem_iff.1 (List.mem_flatten.2 ⟨b, hb, hy⟩)
        rcases List.mem_cons.1 this with rfl | h
        · exact le_rfl
        · exact hxl y h
    -- the block of `x` starts with `x`
    obtain ⟨b', rfl⟩ : ∃ b', b = x :: b' := by
      cases b with
      | nil => exact absurd rfl (hn _ hb)
      | cons a r =>
        have hs1 := hsb _ hb
        have h1 : x ≤ a := hge a (by simp)
        have h2 : a ≤ x := by
          rcases List.mem_cons.1 hxb with h | h
          · exact h ▸ le_rfl
          · exact (List.pairwise_cons.1 hs1).1 x h
        have : a = x := le_antisymm h2 h1
        exact ⟨r, by rw [this]⟩
    have hbp : bs.Perm ((x :: b') :: bs.erase (x :: b')) := List.perm_cons_erase hb
    have hrest : (b' ++ (bs.erase (x :: b')).flatten).Perm xs := by
      have h1 : bs.flatten.Perm ((x :: b') :: bs.erase (x :: b')).flatten :=
        hbp.flatten
      have h2 := h1.symm.trans hp
      simp only [List.flatten_cons, List.cons_append] at h2
      exact (List.perm_cons x).1 h2
    have hn2 : ∀ c ∈ bs.erase (x :: b'), c ≠ [] := fun c hc => hn c (List.mem_of_mem_erase hc)
    have hs2 : ∀ c ∈ bs.erase (x :: b'), c.Pairwise (· ≤ ·) :=
      fun c hc => hsb c (List.mem_of_mem_erase hc)
    by_cases hb' : b' = []
    · subst hb'
      obtain ⟨cs, hcs, hcp⟩ := setParts_complete xs hxs (bs.erase [x]) (by simpa using hrest)
        hn2 hs2
      refine ⟨[x] :: cs, ?_, ?_⟩
      · simp only [setParts, List.mem_flatMap, List.mem_cons]
        exact ⟨cs, hcs, Or.inl rfl⟩
      · exact (List.Perm.cons _ hcp).trans hbp.symm
    · have hsb' : b'.Pairwise (· ≤ ·) := (List.pairwise_cons.1 (hsb _ hb)).2
      obtain ⟨cs, hcs, hcp⟩ := setParts_complete xs hxs (b' :: bs.erase (x :: b')) (by
          simpa using hrest)
        (by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | h
          · exact hb'
          · exact hn2 c h)
        (by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | h
          · exact hsb'
          · exact hs2 c h)
      have hmem : b' ∈ cs := hcp.mem_iff.2 (by simp)
      obtain ⟨ds, hds, hdp⟩ := insEach_complete x cs b' hmem
      have herase : cs.erase b' |>.Perm (bs.erase (x :: b')) := by
        have := hcp.erase b'
        simpa using this
      refine ⟨ds, ?_, ?_⟩
      · simp only [setParts, List.mem_flatMap, List.mem_cons]
        exact ⟨cs, hcs, Or.inr hds⟩
      · exact hdp.trans ((List.Perm.cons _ herase).trans hbp.symm)

/-! ## `prodCands` -/

/-- `prodCands bmax Es` lists exactly the concatenations `g₁ ++ … ++ g_n`, `g_i ∈ E_i`, of total
length at most `bmax`. -/
theorem mem_prodCands (bmax : Nat) : ∀ (Es : List (List (List Nat))) (m : List Nat),
    m ∈ prodCands bmax Es ↔
      ∃ gs : List (List Nat), List.Forall₂ (fun g E => g ∈ E) gs Es ∧ m = gs.flatten ∧
        m.length ≤ bmax
  | [], m => by
    simp only [prodCands, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], List.Forall₂.nil, by simp, by simp⟩
    · rintro ⟨gs, h, rfl, -⟩
      cases h; simp
  | E :: Es, m => by
    simp only [prodCands, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨acc, hacc, g, ⟨hg, hlen⟩, rfl⟩
      obtain ⟨gs, hF, rfl, hl⟩ := (mem_prodCands bmax Es acc).1 hacc
      exact ⟨g :: gs, List.Forall₂.cons hg hF, by simp, by rw [List.length_append]; omega⟩
    · rintro ⟨gs, hF, rfl, hl⟩
      cases hF with
      | cons hg hF =>
        rename_i g gs'
        refine ⟨gs'.flatten, (mem_prodCands bmax Es _).2 ⟨gs', hF, rfl, ?_⟩, g, ⟨hg, ?_⟩, rfl⟩
        · have hl' : g.length + gs'.flatten.length ≤ bmax := by
            simpa only [List.flatten_cons, List.length_append] using hl
          omega
        · have hl' : g.length + gs'.flatten.length ≤ bmax := by
            simpa only [List.flatten_cons, List.length_append] using hl
          omega

#print axioms mem_cwr
#print axioms setParts_sound
#print axioms setParts_complete
#print axioms mem_prodCands

end VanishingSums.Search
