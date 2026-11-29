import Mathlib
import VanishingSums.Defs

/-!
# M2: pure-math reduction lemmas (P1 to P4)

Proofs of the statements in `Statement.lean` (its frozen theorems are closed with these lemmas).
-/

namespace VanishingSums

open Polynomial

/-- finrank of `ℚ(ζ)` for a primitive `n`-th root `ζ` in `ℂ`. -/
theorem finrank_adjoin_prim (n : ℕ) [NeZero n] (ζ : ℂ) (h : IsPrimitiveRoot ζ n) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = n.totient := by
  have := h.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact IsCyclotomicExtension.finrank (IntermediateField.adjoin ℚ {ζ})
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne n)))

/-- Product of coprime-order primitive roots. -/
theorem isPrimitiveRoot_mul_coprime {a b : ℕ} {x y : ℂ} (hx : IsPrimitiveRoot x a)
    (hy : IsPrimitiveRoot y b) (h : Nat.Coprime a b) : IsPrimitiveRoot (x * y) (a * b) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rwa [← hx.eq_orderOf, ← hy.eq_orderOf]), hx.eq_orderOf, hy.eq_orderOf]

/-- Relative degree: for `p` prime not dividing `m`, `ζp` has degree `p - 1` over `ℚ(ζm)`. -/
theorem natDegree_minpoly_rel (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp ζm : ℂ) (hζp : IsPrimitiveRoot ζp p) (hζm : IsPrimitiveRoot ζm m) :
    (minpoly (IntermediateField.adjoin ℚ {ζm}) ζp).natDegree = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m := ⟨hm.ne'⟩
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζm} with hK
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  have hη : IsPrimitiveRoot (ζp * ζm) (p * m) := isPrimitiveRoot_mul_coprime hζp hζm hcop
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
  have hint : IsIntegral K ζp := (hζp.isIntegral hp.pos).tower_top
  set F' : IntermediateField K ℂ := IntermediateField.adjoin K {ζp} with hF'
  have h1 : Module.finrank K F' = (minpoly K ζp).natDegree := by
    rw [hF', IntermediateField.adjoin.finrank hint]
  have hmemK : ζm ∈ IntermediateField.adjoin ℚ ({ζp * ζm} : Set ℂ) := by
    have h' : IsPrimitiveRoot ((ζp * ζm) ^ p) (p * m / p) := hη.pow_of_dvd hp.ne_zero (dvd_mul_right _ _)
    rw [Nat.mul_div_cancel_left _ hp.pos] at h'
    obtain ⟨i, -, hi⟩ := h'.eq_pow_of_pow_eq_one hζm.pow_eq_one
    have hm' := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζp * ζm)) (p * i)
    rw [pow_mul] at hm'
    rwa [hi] at hm'
  have hmemP : ζp ∈ IntermediateField.adjoin ℚ ({ζp * ζm} : Set ℂ) := by
    have h' : IsPrimitiveRoot ((ζp * ζm) ^ m) (p * m / m) := hη.pow_of_dvd hm.ne' (dvd_mul_left _ _)
    rw [Nat.mul_div_cancel _ hm] at h'
    obtain ⟨i, -, hi⟩ := h'.eq_pow_of_pow_eq_one hζp.pow_eq_one
    have hm' := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζp * ζm)) (m * i)
    rw [pow_mul] at hm'
    rwa [hi] at hm'
  have h2 : F'.restrictScalars ℚ = IntermediateField.adjoin ℚ ({ζp * ζm} : Set ℂ) := by
    rw [hF', IntermediateField.restrictScalars_adjoin_eq_sup]
    apply le_antisymm
    · apply sup_le
      · show K ≤ _
        rw [hK, IntermediateField.adjoin_simple_le_iff]
        exact hmemK
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact hmemP
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (le_sup_right (a := K.restrictScalars ℚ) (IntermediateField.mem_adjoin_simple_self ℚ ζp))
        (le_sup_left (b := IntermediateField.adjoin ℚ {ζp}) (IntermediateField.mem_adjoin_simple_self ℚ ζm))
  have h3 : Module.finrank ℚ F' = (p * m).totient := by
    have := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) h2
    rw [← finrank_adjoin_prim (p * m) _ hη]
    exact this
  have : Module.Free K F' := Module.Free.of_divisionRing K F'
  have h4 := Module.finrank_mul_finrank ℚ K F'
  rw [h3, h1, hK, finrank_adjoin_prim m ζm hζm, Nat.totient_mul hcop,
    Nat.totient_prime hp] at h4
  have : 0 < m.totient := Nat.totient_pos.2 hm
  have h5 : (minpoly K ζp).natDegree * m.totient = (p - 1) * m.totient := by
    rw [mul_comm]; exact h4
  exact Nat.eq_of_mul_eq_mul_right ‹_› h5

/-- P1 (CDK Proposition 2.3, linear-algebra core): same statement as `cdk_prop23_vanish`. -/
theorem cdk_prop23_vanish' (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp ζm : ℂ) (hζp : IsPrimitiveRoot ζp p) (hζm : IsPrimitiveRoot ζm m)
    (x : Fin p → ℂ) (hx : ∀ j, x j ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ)) :
    (∑ j : Fin p, ζp ^ (j : ℕ) * x j = 0) ↔ ∀ i j, x i = x j := by
  have hgeom : ∑ j : Fin p, ζp ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ζp ^ j) p]
    exact hζp.geom_sum_eq_zero hp.one_lt
  constructor
  · intro hsum
    set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζm} with hK
    have hdeg := natDegree_minpoly_rel p m hp hpm hm ζp ζm hζp hζm
    have hsub : Algebra.adjoin ℤ ({ζm} : Set ℂ) ≤ K.toSubalgebra.restrictScalars ℤ :=
      Algebra.adjoin_le (by
        rw [Set.singleton_subset_iff]
        exact IntermediateField.mem_adjoin_simple_self ℚ ζm)
    have hxK : ∀ j, x j ∈ K := fun j => hsub (hx j)
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
    simp only [Nat.add_sub_cancel] at hdeg
    rw [Fin.sum_univ_castSucc] at hsum hgeom
    simp only [Fin.val_castSucc, Fin.val_last] at hsum hgeom
    let a : Fin n → K := fun i => ⟨x (Fin.castSucc i) - x (Fin.last n), sub_mem (hxK _) (hxK _)⟩
    let R : K[X] := ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
    have hR : Polynomial.aeval ζp R = 0 := by
      simp only [R, map_sum, map_mul, aeval_C, aeval_X, map_pow]
      have : ∀ i : Fin n, (algebraMap K ℂ (a i)) * ζp ^ (i : ℕ)
          = ζp ^ (i : ℕ) * x (Fin.castSucc i) - ζp ^ (i : ℕ) * x (Fin.last n) := by
        intro i; simp only [a]; show (x (Fin.castSucc i) - x (Fin.last n)) * _ = _; ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h2 : ∑ i : Fin n, ζp ^ (i : ℕ) = -ζp ^ n := by linear_combination hgeom
      have h3 : ∑ i : Fin n, ζp ^ (i : ℕ) * x (Fin.castSucc i) = - ζp ^ n * x (Fin.last n) := by
        linear_combination hsum
      rw [h3, h2]; ring
    have hRz : R = 0 := by
      by_contra hne
      have hlt : R.degree < n := by
        simpa [R] using Polynomial.degree_sum_fin_lt (fun i : Fin n => a i)
      have hle := minpoly.degree_le_of_ne_zero K ζp hne hR
      have hint : IsIntegral K ζp := (hζp.isIntegral (Nat.succ_pos n)).tower_top
      have hmd : (minpoly K ζp).degree = n := by
        rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]
      rw [hmd] at hle
      exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
    have hcoef : ∀ i : Fin n, x (Fin.castSucc i) = x (Fin.last n) := by
      intro i
      have h0 : R.coeff (i : ℕ) = 0 := by rw [hRz]; simp
      have : R.coeff (i : ℕ) = a i := by
        show (Polynomial.lcoeff K (i : ℕ)) R = _
        simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          rw [if_neg (by exact fun h => hb (Fin.ext h.symm))]
        · simp
      rw [this] at h0
      have h1 : (a i : ℂ) = 0 := by rw [h0]; rfl
      simp only [a] at h1
      exact sub_eq_zero.1 h1
    have key : ∀ i : Fin (n + 1), x i = x (Fin.last n) := by
      intro i
      refine Fin.lastCases rfl (fun j => hcoef j) i
    intro i j
    rw [key i, key j]
  · intro h
    have : ∀ j : Fin p, x j = x ⟨0, hp.pos⟩ := fun j => h _ _
    simp only [this, ← Finset.sum_mul]
    rw [hgeom, zero_mul]

/-! ## P2 ingredients -/

/-- Splitting a multiset sum along any classification function. -/
theorem sum_fiber (p : ℕ) (cls : ℂ → Fin p) (s : Multiset ℂ) :
    s.sum = ∑ a : Fin p, (s.filter (fun z => cls z = a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have e1 : ∀ a : Fin p, ((z ::ₘ s).filter (fun z => cls z = a)).sum
        = (if cls z = a then z else 0) + (s.filter (fun z => cls z = a)).sum := by
      intro a; rw [Multiset.filter_cons]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Multiset.sum_cons, ← ih]
    simp

/-- Residue classes of exponents mod `p`. -/
theorem exists_cls (p : ℕ) (hp : 0 < p) (ζ : ℂ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ∃ e : ℕ, z = ζ ^ e) :
    ∃ cls : ℂ → Fin p, ∀ z ∈ s, ∃ k : ℕ, z = ζ ^ ((cls z : ℕ) + p * k) := by
  classical
  refine ⟨fun z => if h : ∃ e : ℕ, z = ζ ^ e then ⟨(Classical.choose h) % p, Nat.mod_lt _ hp⟩
    else ⟨0, hp⟩, fun z hz => ?_⟩
  have h := hs z hz
  simp only [dif_pos h]
  refine ⟨Classical.choose h / p, ?_⟩
  rw [Nat.mod_add_div]
  exact Classical.choose_spec h

/-- Ending of Mann's argument: if every residue class sums to zero, minimality forces one class. -/
theorem core_end (n p m : ℕ) (hn : n = p * m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n)
    (s : Multiset ℂ) (hmin : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (cls : ℂ → Fin p) (hcls : ∀ z ∈ s, ∃ k : ℕ, z = ζ ^ ((cls z : ℕ) + p * k))
    (hall : ∀ a : Fin p, (s.filter (fun z => cls z = a)).sum = 0) :
    ∀ z ∈ s, z ^ m = 1 := by
  obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hmin.2.1
  have hG : s.filter (fun z => cls z = cls z0) = s := by
    by_contra hne
    refine hmin.2.2.2 _ (Multiset.filter_le _ _) ?_ hne (hall _)
    intro h0
    have : z0 ∈ s.filter (fun z => cls z = cls z0) := Multiset.mem_filter.2 ⟨hz0, rfl⟩
    rw [h0] at this; simp at this
  have hcl : ∀ z ∈ s, cls z = cls z0 := fun z hz => by
    have : z ∈ s.filter (fun z => cls z = cls z0) := by rw [hG]; exact hz
    exact (Multiset.mem_filter.1 this).2
  obtain ⟨k1, hk1⟩ := hcls 1 h1
  have hpn : p ∣ n := ⟨m, hn⟩
  have h1' : n ∣ (cls 1 : ℕ) + p * k1 := (hζ.pow_eq_one_iff_dvd _).1 hk1.symm
  have : p ∣ (cls 1 : ℕ) := by
    have := (hpn.trans h1')
    exact (Nat.dvd_add_left (dvd_mul_right p k1)).1 this
  have h0 : (cls 1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt this (cls 1).2
  intro z hz
  obtain ⟨k, hk⟩ := hcls z hz
  rw [hcl z hz, ← hcl 1 h1, h0, zero_add] at hk
  rw [hk, ← pow_mul, show p * k * m = n * k by rw [hn]; ring, pow_mul, hζ.pow_eq_one, one_pow]

/-- Linear independence of `1, α, …, α^{d-1}` over `K` from the degree of the minimal polynomial. -/
theorem lin_indep_of_degree (K : IntermediateField ℚ ℂ) (α : ℂ) (hint : IsIntegral K α) (d : ℕ)
    (hdeg : (minpoly K α).natDegree = d) (c : Fin d → K)
    (h : ∑ i : Fin d, (c i : ℂ) * α ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  let R : K[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ)
  have hR : Polynomial.aeval α R = 0 := by
    simp only [R, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    exact h
  have hRz : R = 0 := by
    by_contra hne
    have hlt : R.degree < d := by
      simpa [R] using Polynomial.degree_sum_fin_lt (fun i : Fin d => c i)
    have hle := minpoly.degree_le_of_ne_zero K α hne hR
    have hmd : (minpoly K α).degree = d := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]
    rw [hmd] at hle
    exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
  intro i
  have h0 : R.coeff (i : ℕ) = 0 := by rw [hRz]; simp
  have : R.coeff (i : ℕ) = c i := by
    show (Polynomial.lcoeff K (i : ℕ)) R = _
    simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (by exact fun h => hb (Fin.ext h.symm))]
    · simp
  rw [this] at h0
  exact h0

/-- Case `p ∣ m`: `ζ` has degree `p` over `ℚ(ζ^p)` when `ζ` is primitive of order `p * m`. -/
theorem natDegree_minpoly_pow (p m : ℕ) (hp : p.Prime) (hpm : p ∣ m) (hm : 0 < m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (p * m)) :
    (minpoly (IntermediateField.adjoin ℚ ({ζ ^ p} : Set ℂ)) ζ).natDegree = p := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
  have hζp : IsPrimitiveRoot (ζ ^ p) m := by
    have h' := hζ.pow_of_dvd hp.ne_zero (dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ hp.pos] at h'
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ ^ p} : Set ℂ) with hK
  have hint : IsIntegral K ζ := (hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne _))).tower_top
  set F' : IntermediateField K ℂ := IntermediateField.adjoin K {ζ} with hF'
  have h1 : Module.finrank K F' = (minpoly K ζ).natDegree := by
    rw [hF', IntermediateField.adjoin.finrank hint]
  have h2 : F'.restrictScalars ℚ = IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
    rw [hF', IntermediateField.restrictScalars_adjoin_eq_sup]
    apply sup_eq_right.2
    show K ≤ _
    rw [hK, IntermediateField.adjoin_simple_le_iff]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) _
  have h3 : Module.finrank ℚ F' = (p * m).totient := by
    have := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) h2
    rw [← finrank_adjoin_prim (p * m) _ hζ]
    exact this
  have : Module.Free K F' := Module.Free.of_divisionRing K F'
  have h4 := Module.finrank_mul_finrank ℚ K F'
  rw [h3, h1, hK, finrank_adjoin_prim m _ hζp, Nat.totient_mul_of_dvd hpm] at h4
  have : 0 < m.totient := Nat.totient_pos.2 hm
  have h5 : (minpoly K ζ).natDegree * m.totient = p * m.totient := by
    rw [mul_comm]; exact h4
  exact Nat.eq_of_mul_eq_mul_right ‹_› h5

/-- If `∑ ζ^a x_a = 0` with `x_a = ∑_{z ∈ G a} z / ζ^a`, then the class sums are those of `x`. -/
theorem class_sum_eq (s : Multiset ℂ) (p : ℕ) (cls : ℂ → Fin p) (ζ : ℂ) (hζ : ζ ≠ 0) (a : Fin p) :
    ζ ^ (a : ℕ) * ((s.filter (fun z => cls z = a)).map (fun z => z / ζ ^ (a : ℕ))).sum
      = (s.filter (fun z => cls z = a)).sum := by
  have : ζ ^ (a : ℕ) ≠ 0 := pow_ne_zero _ hζ
  rw [← Multiset.sum_map_mul_left]
  congr 1
  rw [Multiset.map_congr rfl (g := id) (fun z _ => mul_div_cancel₀ z this)]
  simp

/-- Case `p ∣ m` of Mann's argument. -/
theorem mann_caseB (s : Multiset ℂ) (hmin : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (hz : ∀ z ∈ s, z ^ (p * m) = 1) : ∀ z ∈ s, z ^ m = 1 := by
  have hn0 : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm.ne'
  have : NeZero (p * m) := ⟨hn0⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p * m : ℕ) : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (p * m) := Complex.isPrimitiveRoot_exp _ hn0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hs : ∀ z ∈ s, ∃ e : ℕ, z = ζ ^ e := fun z hz' => by
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (hz z hz')
    exact ⟨e, he.symm⟩
  obtain ⟨cls, hcls⟩ := exists_cls p hp.pos ζ s hs
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ ^ p} : Set ℂ) with hK
  have hint : IsIntegral K ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hn0)).tower_top
  have hmem : ∀ a : Fin p, ∀ z ∈ s.filter (fun z => cls z = a), z / ζ ^ (a : ℕ) ∈ K := by
    intro a z hzG
    obtain ⟨hzs, hza⟩ := Multiset.mem_filter.1 hzG
    obtain ⟨k, hk⟩ := hcls z hzs
    rw [hza] at hk
    rw [hk, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hζ0), pow_mul]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
  let x : Fin p → K := fun a => ⟨((s.filter (fun z => cls z = a)).map
    (fun z => z / ζ ^ (a : ℕ))).sum, multiset_sum_mem _ (by
      intro y hy
      obtain ⟨z, hzG, rfl⟩ := Multiset.mem_map.1 hy
      exact hmem a z hzG)⟩
  have hsum : ∑ a : Fin p, (x a : ℂ) * ζ ^ (a : ℕ) = 0 := by
    have h0 := hmin.2.2.1
    rw [sum_fiber p cls s] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← class_sum_eq s p cls ζ hζ0 a, mul_comm]
  have hdeg := natDegree_minpoly_pow p m hp hpm hm ζ hζ
  have hx0 := lin_indep_of_degree K ζ hint p hdeg x hsum
  have hall : ∀ a : Fin p, (s.filter (fun z => cls z = a)).sum = 0 := by
    intro a
    rw [← class_sum_eq s p cls ζ hζ0 a]
    have : (x a : ℂ) = 0 := by rw [hx0 a]; rfl
    simp only [x] at this
    rw [this, mul_zero]
  exact core_end (p * m) p m rfl ζ hζ s hmin h1 cls hcls hall

/-- Case `p ∤ m` of Mann's argument: the prime `p` is at most the weight. -/
theorem mann_caseA (s : Multiset ℂ) (hmin : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (hz : ∀ z ∈ s, z ^ (p * m) = 1) (hno : ¬ ∀ z ∈ s, z ^ m = 1) : p ≤ Multiset.card s := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  set ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p : ℕ) : ℂ)) with hζpdef
  set ζm : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m : ℕ) : ℂ)) with hζmdef
  have hζp : IsPrimitiveRoot ζp p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  have hζm : IsPrimitiveRoot ζm m := Complex.isPrimitiveRoot_exp _ hm.ne'
  have hζ : IsPrimitiveRoot (ζp * ζm) (p * m) := isPrimitiveRoot_mul_coprime hζp hζm hcop
  have hζp0 : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  have hs : ∀ z ∈ s, ∃ e : ℕ, z = (ζp * ζm) ^ e := fun z hz' => by
    have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (hz z hz')
    exact ⟨e, he.symm⟩
  obtain ⟨cls, hcls⟩ := exists_cls p hp.pos (ζp * ζm) s hs
  have hmem : ∀ a : Fin p, ∀ z ∈ s.filter (fun z => cls z = a),
      z / ζp ^ (a : ℕ) ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) := by
    intro a z hzG
    obtain ⟨hzs, hza⟩ := Multiset.mem_filter.1 hzG
    obtain ⟨k, hk⟩ := hcls z hzs
    rw [hza] at hk
    have : z / ζp ^ (a : ℕ) = ζm ^ ((a : ℕ) + p * k) := by
      rw [hk, mul_pow, pow_add ζp, pow_mul ζp, hζp.pow_eq_one, one_pow, mul_one,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hζp0)]
    rw [this]
    exact pow_mem (Algebra.subset_adjoin rfl) _
  let x : Fin p → ℂ := fun a => ((s.filter (fun z => cls z = a)).map
    (fun z => z / ζp ^ (a : ℕ))).sum
  have hx : ∀ a, x a ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) := fun a =>
    multiset_sum_mem _ (by
      intro y hy
      obtain ⟨z, hzG, rfl⟩ := Multiset.mem_map.1 hy
      exact hmem a z hzG)
  have hsum : ∑ a : Fin p, ζp ^ (a : ℕ) * x a = 0 := by
    have h0 := hmin.2.2.1
    rw [sum_fiber p cls s] at h0
    rw [← h0]
    exact Finset.sum_congr rfl (fun a _ => class_sum_eq s p cls ζp hζp0 a)
  have hall_eq := (cdk_prop23_vanish' p m hp hpm hm.bot_lt ζp ζm hζp hζm x hx).1 hsum
  by_contra hlt
  push_neg at hlt
  have hempty : ∃ a : Fin p, s.filter (fun z => cls z = a) = 0 := by
    by_contra hne
    push_neg at hne
    have hex : ∀ a : Fin p, ∃ z ∈ s, cls z = a := fun a => by
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hne a)
      exact ⟨z, Multiset.mem_filter.1 hz⟩
    choose f hf using hex
    have hinj : Function.Injective f := fun a b hab => by
      rw [← (hf a).2, ← (hf b).2, hab]
    have h1 : p ≤ s.toFinset.card := by
      have := Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Fin p))) (t := s.toFinset)
        (fun a _ => by simpa using (hf a).1) (hinj.injOn)
      simpa using this
    exact absurd (h1.trans (Multiset.toFinset_card_le s)) (not_le.2 hlt)
  obtain ⟨a0, ha0⟩ := hempty
  have hx0 : ∀ a, x a = 0 := fun a => by
    rw [hall_eq a a0]
    simp [x, ha0]
  have hall : ∀ a : Fin p, (s.filter (fun z => cls z = a)).sum = 0 := by
    intro a
    rw [← class_sum_eq s p cls ζp hζp0 a]
    have := hx0 a
    simp only [x] at this
    rw [this, mul_zero]
  exact hno (core_end (p * m) p m rfl (ζp * ζm) hζ s hmin h1 cls hcls hall)

/-- P2 (Mann's reduction, CDK Lemma 2.1): same statement as `mann_reduction`. -/
theorem mann_reduction' (s : Multiset ℂ) (hs : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s) :
    ∃ n : ℕ, Squarefree n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ Multiset.card s) ∧
      ∀ z ∈ s, z ^ n = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∀ z ∈ s, z ^ n = 1 := by
    have hroot : ∀ z ∈ s, ∃ k : ℕ, 0 < k ∧ z ^ k = 1 := hs.1
    choose! ord hord using hroot
    refine ⟨(s.map ord).prod, ?_, fun z hz => ?_⟩
    · exact Multiset.prod_pos (fun k hk => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hk
        exact (hord z hz).1)
    · obtain ⟨c, hc⟩ := Multiset.dvd_prod (Multiset.mem_map_of_mem ord hz)
      rw [hc, pow_mul, (hord z hz).2, one_pow]
  set n := Nat.find hex with hn
  have hnspec := Nat.find_spec hex
  have hmin : ∀ m, m < n → ¬ (0 < m ∧ ∀ z ∈ s, z ^ m = 1) := fun m hm => Nat.find_min hex hm
  have key : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ (n / p) ∧ p ≤ Multiset.card s := by
    intro p hp hpn
    obtain ⟨m, hm⟩ := hpn
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; exact absurd hm hnspec.1.ne'
      · exact h
    have hmlt : m < n := by
      rw [hm]; nlinarith [hp.two_le]
    have hno : ¬ ∀ z ∈ s, z ^ m = 1 := fun h => hmin m hmlt ⟨hmpos, h⟩
    have hz : ∀ z ∈ s, z ^ (p * m) = 1 := by rw [← hm]; exact hnspec.2
    have hdiv : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ hp.pos]
    rw [hdiv]
    by_cases hpm : p ∣ m
    · exact absurd (mann_caseB s hs h1 p m hp hmpos hpm hz) hno
    · exact ⟨hpm, mann_caseA s hs h1 p m hp hmpos hpm hz hno⟩
  refine ⟨n, ?_, fun p hp hpn => (key p hp hpn).2, hnspec.2⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have := (key p hp hpn).1
  apply this
  obtain ⟨c, hc⟩ := hpp
  have : n / p = p * c := by
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [this]; exact dvd_mul_right _ _

/-- The elementary step of review-m1: squarefree with all primes `≤ 17` divides `510510`. -/
theorem squarefree_dvd_N17 (n : ℕ) (hsq : Squarefree n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 17) :
    n ∣ N17 := by
  have hsub : n.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpr, hd, -⟩ := hp
    have h17 := h p hpr hd
    have h2 := hpr.two_le
    interval_cases p <;> first | (simp; done) | (exfalso; revert hpr; norm_num)
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (by decide +kernel)

end VanishingSums
