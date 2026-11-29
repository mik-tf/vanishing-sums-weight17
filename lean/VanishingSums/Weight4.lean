import Mathlib
import VanishingSums.Defs
import VanishingSums.Reduction

/-!
# M2 toy check: no minimal vanishing sum of weight 4 (via `mann_reduction'`).
-/

namespace VanishingSums

/-- Rotating a minimal vanishing sum by the inverse of one of its terms keeps it minimal and
puts `1` in it. -/
theorem rotate_min (s : Multiset ℂ) (hs : IsMinimalVanishing s) (z0 : ℂ) (hz0 : z0 ∈ s) :
    IsMinimalVanishing (s.map (fun x => z0⁻¹ * x)) ∧ (1 : ℂ) ∈ s.map (fun x => z0⁻¹ * x) := by
  obtain ⟨k0, hk0pos, hk0⟩ := hs.1 z0 hz0
  have hz0ne : z0 ≠ 0 := by
    intro h; rw [h, zero_pow hk0pos.ne'] at hk0; exact zero_ne_one hk0
  have hback : ∀ t : Multiset ℂ, (t.map (fun x => z0 * x)).map (fun x => z0⁻¹ * x) = t := by
    intro t
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id t]
    exact Multiset.map_congr rfl (fun x _ => by simp [hz0ne])
  have hfwd : ∀ t : Multiset ℂ, (t.map (fun x => z0⁻¹ * x)).map (fun x => z0 * x) = t := by
    intro t
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id t]
    exact Multiset.map_congr rfl (fun x _ => by simp [hz0ne])
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Multiset.mem_map.2 ⟨z0, hz0, by simp [hz0ne]⟩⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hw
    obtain ⟨kx, hkxpos, hkx⟩ := hs.1 x hx
    refine ⟨k0 * kx, Nat.mul_pos hk0pos hkxpos, ?_⟩
    rw [mul_pow, inv_pow, pow_mul, hk0, one_pow, inv_one, one_mul, mul_comm k0 kx, pow_mul, hkx,
      one_pow]
  · intro h
    exact hs.2.1 (Multiset.map_eq_zero.1 h)
  · rw [Multiset.sum_map_mul_left]
    simp [hs.2.2.1]
  · intro t ht htne htne2
    set t' := t.map (fun x => z0 * x) with ht'
    have hle : t' ≤ s := by
      have := Multiset.map_le_map (f := fun x => z0 * x) ht
      rwa [hfwd] at this
    have hne0 : t' ≠ 0 := fun h => htne (Multiset.map_eq_zero.1 h)
    have hnes : t' ≠ s := by
      intro h
      apply htne2
      rw [← hback t, ← ht', h]
    intro hsum
    apply hs.2.2.2 t' hle hne0 hnes
    rw [ht', Multiset.sum_map_mul_left]
    simp [hsum]

/-- Squarefree with all primes `≤ 4` divides `6`. -/
theorem squarefree_dvd_six (n : ℕ) (hsq : Squarefree n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 4) :
    n ∣ 6 := by
  have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpr, hd, -⟩ := hp
    have h4 := h p hpr hd
    have h2 := hpr.two_le
    interval_cases p <;> first | (simp; done) | (exfalso; revert hpr; norm_num)
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (by decide)

/-! ### The weight 4 toy check -/

/-- Coordinates of `ζ ^ i` in the basis `1, ζ` (with `ζ ^ 2 = ζ - 1`). -/
def cA : Fin 6 → ℤ := ![1, 0, -1, -1, 0, 1]
def cB : Fin 6 → ℤ := ![0, 1, 1, 0, -1, -1]

theorem key4 : ∀ i j k m : Fin 6, cA i + cA j + cA k + cA m = 0 → cB i + cB j + cB k + cB m = 0 →
    (cA i + cA j = 0 ∧ cB i + cB j = 0) ∨ (cA i + cA k = 0 ∧ cB i + cB k = 0) ∨
    (cA i + cA m = 0 ∧ cB i + cB m = 0) ∨ (cA j + cA k = 0 ∧ cB j + cB k = 0) ∨
    (cA j + cA m = 0 ∧ cB j + cB m = 0) ∨ (cA k + cA m = 0 ∧ cB k + cB m = 0) := by
  decide +kernel

theorem zeta_sq (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) : ζ ^ 2 = ζ - 1 := by
  have h6 : ζ ^ 6 = 1 := hζ.pow_eq_one
  have h3 : ζ ^ 3 = -1 := by
    have hne : ζ ^ 3 ≠ 1 := by
      intro h; have := hζ.dvd_of_pow_eq_one 3 h; omega
    have : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linear_combination h
  have hne2 : ζ + 1 ≠ 0 := by
    intro h
    have : ζ = -1 := by linear_combination h
    rw [this] at h6
    norm_num at h6
    have h2 : ζ ^ 2 ≠ 1 := by
      intro h; have := hζ.dvd_of_pow_eq_one 2 h; omega
    rw [this] at h2; norm_num at h2
  have : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne2
  · linear_combination h

theorem zeta_indep (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (a b : ℤ) (h : (a : ℂ) + b * ζ = 0) :
    a = 0 ∧ b = 0 := by
  have h2 := zeta_sq ζ hζ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have hre2 := congrArg Complex.re h2
  have him2 := congrArg Complex.im h2
  simp [pow_two] at hre him hre2 him2
  have hb : b = 0 := by
    by_contra hb
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hi : ζ.im = 0 := by
      rcases him with h | h
      · exact absurd (by exact_mod_cast h) hb
      · exact h
    rw [hi] at hre2
    nlinarith [sq_nonneg (ζ.re - 1 / 2)]
  subst hb
  simp at h
  exact ⟨h, rfl⟩

theorem pow_coord (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (i : Fin 6) :
    ζ ^ (i : ℕ) = (cA i : ℂ) + (cB i : ℂ) * ζ := by
  have h2 := zeta_sq ζ hζ
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * h2
  have h4 : ζ ^ 4 = -ζ := by linear_combination ζ * h3
  have h5 : ζ ^ 5 = 1 - ζ := by linear_combination ζ ^ 2 * h3 - h2
  fin_cases i <;> simp [cA, cB] <;>
    (first | linear_combination h2 | linear_combination h3 | linear_combination h4 | linear_combination h5)

theorem exists_fin (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (z : ℂ) (hz : z ^ 6 = 1) :
    ∃ i : Fin 6, ζ ^ (i : ℕ) = z := by
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one hz
  exact ⟨⟨i, hi⟩, h⟩

theorem pair_zero (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (i j : Fin 6)
    (h : cA i + cA j = 0 ∧ cB i + cB j = 0) : ζ ^ (i : ℕ) + ζ ^ (j : ℕ) = 0 := by
  rw [pow_coord ζ hζ i, pow_coord ζ hζ j]
  have h1 : ((cA i : ℤ) : ℂ) + (cA j : ℤ) = 0 := by exact_mod_cast h.1
  have h2 : ((cB i : ℤ) : ℂ) + (cB j : ℤ) = 0 := by exact_mod_cast h.2
  linear_combination h1 + ζ * h2

theorem pair_contra (a b c d x y : ℂ) (hsub : [x, y].Sublist [a, b, c, d]) (hsum : x + y = 0)
    (hs : IsMinimalVanishing (([a, b, c, d] : List ℂ) : Multiset ℂ)) : False := by
  apply hs.2.2.2 (([x, y] : List ℂ) : Multiset ℂ) (Multiset.coe_le.2 hsub.subperm) (by simp)
  · intro h; have := congrArg Multiset.card h; simp at this
  · simpa [add_zero] using hsum

theorem core4 (s : Multiset ℂ) (hs : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (hc : Multiset.card s = 4) : False := by
  obtain ⟨n, hsq, hp, hz⟩ := mann_reduction' s hs h1
  have hn : n ∣ 6 := squarefree_dvd_six n hsq (fun p hp' hd => by have := hp p hp' hd; omega)
  have h6 : ∀ z ∈ s, z ^ 6 = 1 := fun z hz' => by
    obtain ⟨c, hc'⟩ := hn
    rw [hc', pow_mul, hz z hz', one_pow]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, s = (l : Multiset ℂ) := ⟨s.toList, (Multiset.coe_toList _).symm⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at hc
  obtain ⟨i, rfl⟩ := exists_fin ζ hζ a (h6 a (by simp))
  obtain ⟨j, rfl⟩ := exists_fin ζ hζ b (h6 b (by simp))
  obtain ⟨k, rfl⟩ := exists_fin ζ hζ c (h6 c (by simp))
  obtain ⟨m, rfl⟩ := exists_fin ζ hζ d (h6 d (by simp))
  have hsum : ζ ^ (i : ℕ) + ζ ^ (j : ℕ) + ζ ^ (k : ℕ) + ζ ^ (m : ℕ) = 0 := by
    have := hs.2.2.1
    simp at this
    linear_combination this
  rw [pow_coord ζ hζ i, pow_coord ζ hζ j, pow_coord ζ hζ k, pow_coord ζ hζ m] at hsum
  have hz2 := zeta_indep ζ hζ (cA i + cA j + cA k + cA m) (cB i + cB j + cB k + cB m)
    (by push_cast; linear_combination hsum)
  rcases key4 i j k m hz2.1 hz2.2 with h | h | h | h | h | h
  · exact pair_contra _ _ _ _ _ _ (by simp) (pair_zero ζ hζ i j h) hs
  · exact pair_contra _ _ _ _ _ _ (by simp) (pair_zero ζ hζ i k h) hs
  · exact pair_contra _ _ _ _ _ _ (by simp) (pair_zero ζ hζ i m h) hs
  · exact pair_contra _ _ _ _ _ _ (by simp) (pair_zero ζ hζ j k h) hs
  · exact pair_contra _ _ _ _ _ _ (by simp) (pair_zero ζ hζ j m h) hs
  · exact pair_contra _ _ _ _ _ _ (by simp) (pair_zero ζ hζ k m h) hs

/-- No minimal vanishing sum of roots of unity has weight 4. -/
theorem no_minimal_weight4 (s : Multiset ℂ) (hs : IsMinimalVanishing s) : weight s ≠ 4 := by
  intro hw
  have hne : s ≠ 0 := hs.2.1
  obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hmin, h1⟩ := rotate_min s hs z0 hz0
  exact core4 _ hmin h1 (by rw [Multiset.card_map]; exact hw)

#print axioms no_minimal_weight4

end VanishingSums
