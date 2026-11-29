import Mathlib
import VanishingSums.Defs
import VanishingSums.Reduction

/-!
# P3 proofs: `minimal_of_criteria'` and `criteria_of_minimal'`

Proofs of the two statements of `P34.lean` ([CDK, Proposition 2.3] (i) to (iii)), in a separate
file that imports only `Defs` and `Reduction`. The statements are character for character those
of `P34.lean`. No coset splitting is needed: a sub-multiset of `cdkSum p ζp f` is
`cdkSum p ζp g` for some `g j ≤ f j` (Riesz decomposition), and `cdk_prop23_vanish'` applies to
any such `g`.
-/

namespace VanishingSums

/-- Riesz decomposition of a sub-multiset of a sum of two. -/
theorem p3_riesz {α : Type*} [DecidableEq α] (t a R : Multiset α) (h : t ≤ a + R) :
    ∃ x y, x ≤ a ∧ y ≤ R ∧ t = x + y := by
  refine ⟨t ∩ a, t - t ∩ a, Multiset.inter_le_right, ?_, ?_⟩
  · rw [Multiset.le_iff_count] at h ⊢
    intro z
    have := h z
    simp only [Multiset.count_add] at this
    rw [Multiset.count_sub, Multiset.count_inter]
    omega
  · exact (add_tsub_cancel_of_le Multiset.inter_le_left).symm

theorem p3_decomp {ι α : Type*} [DecidableEq α] [DecidableEq ι] (S : Finset ι)
    (s : ι → Multiset α) (t : Multiset α) (h : t ≤ ∑ j ∈ S, s j) :
    ∃ g : ι → Multiset α, (∀ j, g j ≤ s j) ∧ t = ∑ j ∈ S, g j := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    simpa using h
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := p3_riesz t _ _ h
    obtain ⟨g, hg, rfl⟩ := ih y hy
    refine ⟨fun j => if j = a then x else g j, ?_, ?_⟩
    · intro j
      by_cases hj : j = a
      · subst hj; simpa using hx
      · simpa [hj] using hg j
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => by
        have : j ≠ a := fun e => ha (e ▸ hj)
        simp [this])

theorem p3_sum_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : ι → Multiset ℂ) :
    (∑ j ∈ S, s j).sum = ∑ j ∈ S, (s j).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]

theorem p3_cdkSum_sum (p : ℕ) (ζp : ℂ) (g : Fin p → Multiset ℂ) :
    (cdkSum p ζp g).sum = ∑ j : Fin p, ζp ^ (j : ℕ) * (g j).sum := by
  unfold cdkSum
  rw [p3_sum_finset_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Multiset.sum_map_mul_left, Multiset.map_id']

theorem p3_card_cdkSum (p : ℕ) (ζp : ℂ) (g : Fin p → Multiset ℂ) :
    Multiset.card (cdkSum p ζp g) = ∑ j : Fin p, Multiset.card (g j) := by
  unfold cdkSum
  have := map_sum (Multiset.cardHom : Multiset ℂ →+ ℕ)
    (fun j : Fin p => (g j).map (fun x => ζp ^ (j : ℕ) * x)) Finset.univ
  simpa using this

theorem p3_cdkSum_mono (p : ℕ) (ζp : ℂ) {f g : Fin p → Multiset ℂ} (h : ∀ j, g j ≤ f j) :
    cdkSum p ζp g ≤ cdkSum p ζp f :=
  Finset.sum_le_sum (fun j _ => Multiset.map_le_map (h j))

theorem p3_rot_le (p : ℕ) (ζp : ℂ) (f : Fin p → Multiset ℂ) (j : Fin p) (t : Multiset ℂ)
    (ht : t ≤ f j) :
    t.map (fun x => ζp ^ (j : ℕ) * x) ≤ cdkSum p ζp f :=
  le_trans (Multiset.map_le_map ht)
    (Finset.single_le_sum (f := fun j : Fin p => (f j).map (fun x => ζp ^ (j : ℕ) * x))
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j))

theorem p3_mem_adjoin (m : ℕ) (hm : 0 < m) (ζm : ℂ) (hζm : IsPrimitiveRoot ζm m)
    (s : Multiset ℂ) (hs : ∀ z ∈ s, z ^ m = 1) :
    s.sum ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  apply Subalgebra.multiset_sum_mem
  intro z hz
  obtain ⟨k, -, rfl⟩ := hζm.eq_pow_of_pow_eq_one (hs z hz)
  exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζm) k

/-- The vanishing criterion for any tuple of `m`-th-root multisets. -/
theorem p3_vanish_iff (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p) (g : Fin p → Multiset ℂ)
    (hg : ∀ j, ∀ z ∈ g j, z ^ m = 1) :
    (cdkSum p ζp g).sum = 0 ↔ ∀ i j, (g i).sum = (g j).sum := by
  rw [p3_cdkSum_sum]
  exact cdk_prop23_vanish' p m hp hpm hm ζp _ hζp
    (Complex.isPrimitiveRoot_exp m hm.ne') (fun j => (g j).sum)
    (fun j => p3_mem_adjoin m hm _ (Complex.isPrimitiveRoot_exp m hm.ne') _ (hg j))

/-- A sub-multiset of `cdkSum p ζp f` is `cdkSum p ζp g` with `g j ≤ f j`. -/
theorem p3_sub_decomp (p : ℕ) (ζp : ℂ) (hζ0 : ζp ≠ 0) (f : Fin p → Multiset ℂ)
    (t : Multiset ℂ) (ht : t ≤ cdkSum p ζp f) :
    ∃ g : Fin p → Multiset ℂ, (∀ j, g j ≤ f j) ∧ t = cdkSum p ζp g := by
  obtain ⟨h, hh, rfl⟩ := p3_decomp (Finset.univ : Finset (Fin p))
    (fun j => (f j).map (fun x => ζp ^ (j : ℕ) * x)) t ht
  have hpow : ∀ j : Fin p, ζp ^ (j : ℕ) ≠ 0 := fun j => pow_ne_zero _ hζ0
  refine ⟨fun j => (h j).map (fun x => (ζp ^ (j : ℕ))⁻¹ * x), ?_, ?_⟩
  · intro j
    have := Multiset.map_le_map (f := fun x => (ζp ^ (j : ℕ))⁻¹ * x) (hh j)
    simpa [Multiset.map_map, Function.comp_def, inv_mul_cancel_left₀ (hpow j)] using this
  · unfold cdkSum
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Multiset.map_map, Function.comp_def, mul_inv_cancel_left₀ (hpow j)]

theorem minimal_of_criteria' (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p)
    (f : Fin p → Multiset ℂ) (hf : ∀ j, ∀ z ∈ f j, z ^ m = 1)
    (heq : ∀ i j, (f i).sum = (f j).sum)
    (hi : ∀ j, (f j).sum ≠ 0)
    (hii : ∀ j, ∀ t ≤ f j, t ≠ 0 → t ≠ f j → t.sum ≠ 0)
    (hiii : ¬ ∃ z : ℂ, ∀ j, ∃ t ≤ f j, t ≠ 0 ∧ t ≠ f j ∧ t.sum = z) :
    IsMinimalVanishing (cdkSum p ζp f) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hζ0 : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  have hvan : (cdkSum p ζp f).sum = 0 := (p3_vanish_iff p m hp hpm hm ζp hζp f hf).2 heq
  refine ⟨?_, ?_, hvan, ?_⟩
  · intro z hz
    unfold cdkSum at hz
    rw [Multiset.mem_sum] at hz
    obtain ⟨j, -, hz⟩ := hz
    rw [Multiset.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨p * m, Nat.mul_pos hp.pos hm, ?_⟩
    have h1 : (ζp ^ (j : ℕ)) ^ (p * m) = 1 := by
      rw [← pow_mul, show (j : ℕ) * (p * m) = p * ((j : ℕ) * m) by ring, pow_mul,
        hζp.pow_eq_one, one_pow]
    have h2 : y ^ (p * m) = 1 := by
      rw [mul_comm p m, pow_mul, hf j y hy, one_pow]
    rw [mul_pow, h1, h2, one_mul]
  · intro h0
    have h1 : (cdkSum p ζp f).sum = 0 := hvan
    have hc : Multiset.card (cdkSum p ζp f) = 0 := by rw [h0]; simp
    rw [p3_card_cdkSum] at hc
    have : Multiset.card (f ⟨0, hp.pos⟩) = 0 :=
      (Finset.sum_eq_zero_iff.1 hc) ⟨0, hp.pos⟩ (Finset.mem_univ _)
    rw [Multiset.card_eq_zero] at this
    exact hi ⟨0, hp.pos⟩ (by rw [this]; simp)
  · intro t ht ht0 htw htsum
    obtain ⟨g, hg, rfl⟩ := p3_sub_decomp p ζp hζ0 f t ht
    have hgm : ∀ j, ∀ z ∈ g j, z ^ m = 1 := fun j z hz => hf j z (Multiset.mem_of_le (hg j) hz)
    have hge := (p3_vanish_iff p m hp hpm hm ζp hζp g hgm).1 htsum
    set z := (g ⟨0, hp.pos⟩).sum with hz
    have hgz : ∀ j, (g j).sum = z := fun j => hge j _
    by_cases hz0 : z = 0
    · -- every g j is 0 by (ii) and (i)
      apply ht0
      have : ∀ j, g j = 0 := by
        intro j
        by_contra hne
        by_cases hfe : g j = f j
        · exact hi j (by rw [← hfe, hgz, hz0])
        · exact hii j (g j) (hg j) hne hfe (by rw [hgz, hz0])
      unfold cdkSum
      exact Finset.sum_eq_zero (fun j _ => by simp [this j])
    · have hg0 : ∀ j, g j ≠ 0 := by
        intro j h0; apply hz0; rw [← hgz j, h0]; simp
      by_cases hall : ∀ j, g j ≠ f j
      · exact hiii ⟨z, fun j => ⟨g j, hg j, hg0 j, hall j, hgz j⟩⟩
      · push_neg at hall
        obtain ⟨k, hk⟩ := hall
        have hfk : (f k).sum = z := by rw [← hk]; exact hgz k
        apply htw
        have : ∀ j, g j = f j := by
          intro j
          have hfj : (f j).sum = z := by rw [heq j k]; exact hfk
          obtain ⟨u, hu⟩ := exists_add_of_le (hg j)
          have hus : u.sum = 0 := by
            have := congrArg Multiset.sum hu
            rw [Multiset.sum_add, hgz j, hfj] at this
            linear_combination -this
          by_contra hne
          have hu0 : u ≠ 0 := by rintro rfl; apply hne; simpa using hu.symm
          have hufj : u ≠ f j := by
            intro e; apply hg0 j
            have : g j + u = u := by rw [← hu, e]
            simpa using this
          exact hii j u (by rw [hu]; exact Multiset.le_add_left _ _) hu0 hufj hus
        unfold cdkSum
        exact Finset.sum_congr rfl (fun j _ => by rw [this j])

theorem p3_rot_sum (ζp : ℂ) (j : ℕ) (t : Multiset ℂ) :
    (t.map (fun x => ζp ^ j * x)).sum = ζp ^ j * t.sum := by
  rw [Multiset.sum_map_mul_left, Multiset.map_id']

theorem criteria_of_minimal' (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p)
    (f : Fin p → Multiset ℂ) (hf : ∀ j, ∀ z ∈ f j, z ^ m = 1)
    (hne : ∀ j, f j ≠ 0)
    (hmin : IsMinimalVanishing (cdkSum p ζp f)) :
    (∀ i j, (f i).sum = (f j).sum) ∧
    (∀ j, (f j).sum ≠ 0) ∧
    (∀ j, ∀ t ≤ f j, t ≠ 0 → t ≠ f j → t.sum ≠ 0) ∧
    ¬ ∃ z : ℂ, ∀ j, ∃ t ≤ f j, t ≠ 0 ∧ t ≠ f j ∧ t.sum = z := by
  haveI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.2 hp.two_le
  obtain ⟨-, -, hvan, hminl⟩ := hmin
  have heq : ∀ i j, (f i).sum = (f j).sum := (p3_vanish_iff p m hp hpm hm ζp hζp f hf).1 hvan
  have hcard : ∀ j, 0 < Multiset.card (f j) := fun j => Multiset.card_pos.2 (hne j)
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro j h0
    obtain ⟨k, hk⟩ := exists_ne j
    have hT := p3_rot_le p ζp f j (f j) le_rfl
    have hcw : Multiset.card (f j) + Multiset.card (f k) ≤ Multiset.card (cdkSum p ζp f) := by
      rw [p3_card_cdkSum]
      have := Finset.sum_le_sum_of_subset (f := fun i => Multiset.card (f i))
        (Finset.subset_univ {j, k})
      rwa [Finset.sum_pair hk.symm] at this
    refine hminl _ hT ?_ ?_ ?_
    · rw [Ne, Multiset.map_eq_zero]; exact hne j
    · intro e
      have := congrArg Multiset.card e
      rw [Multiset.card_map] at this
      have := hcard k
      omega
    · rw [p3_rot_sum, h0]; simp
  · intro j t ht ht0 htj hs
    have hT := p3_rot_le p ζp f j t ht
    refine hminl _ hT ?_ ?_ ?_
    · rw [Ne, Multiset.map_eq_zero]; exact ht0
    · intro e
      have h1 := congrArg Multiset.card e
      rw [Multiset.card_map] at h1
      have h2 := Multiset.card_le_card (p3_rot_le p ζp f j (f j) le_rfl)
      rw [← e] at h2
      simp only [Multiset.card_map] at h2
      have h3 := Multiset.card_lt_card (lt_of_le_of_ne ht htj)
      omega
    · rw [p3_rot_sum, hs]; simp
  · rintro ⟨z, hz⟩
    choose g hg hg0 hgf hgs using hz
    have hgm : ∀ j, ∀ x ∈ g j, x ^ m = 1 := fun j x hx => hf j x (Multiset.mem_of_le (hg j) hx)
    have hvg : (cdkSum p ζp g).sum = 0 :=
      (p3_vanish_iff p m hp hpm hm ζp hζp g hgm).2 (fun i j => by rw [hgs i, hgs j])
    have hle := p3_cdkSum_mono p ζp hg
    refine hminl _ hle ?_ ?_ ?_
    · intro e
      have := congrArg Multiset.card e
      rw [p3_card_cdkSum] at this
      have h0 : ∀ i, g i = 0 := by simpa using this
      exact hg0 ⟨0, hp.pos⟩ (h0 _)
    · intro e
      have := congrArg Multiset.card e
      rw [p3_card_cdkSum, p3_card_cdkSum] at this
      have hlt : ∑ j, Multiset.card (g j) < ∑ j, Multiset.card (f j) :=
        Finset.sum_lt_sum (fun j _ => Multiset.card_le_card (hg j))
          ⟨⟨0, hp.pos⟩, Finset.mem_univ _,
            Multiset.card_lt_card (lt_of_le_of_ne (hg _) (hgf _))⟩
      omega
    · exact hvg

end VanishingSums
