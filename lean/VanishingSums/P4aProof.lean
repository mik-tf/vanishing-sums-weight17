import Mathlib
import VanishingSums.Defs
import VanishingSums.Reduction
import VanishingSums.Weight4

/-!
# P4a `normal_form'` (Step 1 of paper 7, Proposition 3)

Proof of the statement of `normal_form` in `P34.lean`. Strong induction on the squarefree
exponent `n` of `mann_reduction'`: split by cosets of `μ_m` (`n = p m`, `p` the top prime); if the
sum lies in `μ_m` recurse, else all subsidiary sums are nonempty and we rotate (reindex `Fin p`).
-/

namespace VanishingSums

/-- Coset decomposition: a `p m`-th root of unity is `ζp^j * w` with `w ^ m = 1`. -/
private lemma coset_exists (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p) (z : ℂ) (hz : z ^ (p * m) = 1) :
    ∃ j : Fin p, ∃ w : ℂ, w ^ m = 1 ∧ z = ζp ^ (j : ℕ) * w := by
  have hcop : Nat.Coprime m p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, hk⟩ : ∃ k, m * u = 1 + p * k :=
    ⟨m * u / p, by have := Nat.mod_add_div (m * u) p; rw [hu] at this; omega⟩
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_pow (Nat.mul_pos hp.pos hm).ne'] at hz; exact zero_ne_one hz
  have hxp : (z ^ (m * u)) ^ p = 1 := by
    rw [← pow_mul, show m * u * p = (p * m) * u by ring, pow_mul, hz, one_pow]
  obtain ⟨j, hj, hjx⟩ := hζp.eq_pow_of_pow_eq_one hxp
  have hx : z ^ (m * u) = z * z ^ (p * k) := by rw [hk, pow_add, pow_one]
  refine ⟨⟨j, hj⟩, (z ^ (p * k))⁻¹, ?_, ?_⟩
  · rw [inv_pow, ← pow_mul, show p * k * m = (p * m) * k by ring, pow_mul, hz, one_pow, inv_one]
  · show z = ζp ^ j * _
    rw [hjx, hx]
    field_simp

/-- A squarefree number with all primes `< p` divides `primorial (p - 1)`. -/
private lemma dvd_primorial (m p : ℕ) (hsq : Squarefree m) (h' : ∀ q : ℕ, q.Prime → q ∣ m → q < p) :
    m ∣ primorial (p - 1) := by
  have h := Nat.prod_primeFactors_of_squarefree hsq
  calc m = ∏ q ∈ m.primeFactors, q := h.symm
    _ ∣ primorial (p - 1) := by
      unfold primorial
      apply Finset.prod_dvd_prod_of_subset
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      have := h' q hq.1 hq.2.1
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq.1⟩

/-- Fibers of a classification partition a multiset. -/
private lemma fiber_partition (p : ℕ) (cls : ℂ → Fin p) (s : Multiset ℂ) :
    ∑ j : Fin p, s.filter (fun z => cls z = j) = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have e : ∀ j : Fin p, (a ::ₘ s).filter (fun z => cls z = j)
        = (if cls a = j then ({a} : Multiset ℂ) else 0) + s.filter (fun z => cls z = j) := by
      intro j; rw [Multiset.filter_cons]
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ih]
    simp [Multiset.singleton_add]

/-- The value of `cdkSum`. -/
private lemma cdk_val (p : ℕ) (ζp : ℂ) (f : Fin p → Multiset ℂ) :
    (cdkSum p ζp f).sum = ∑ j : Fin p, ζp ^ (j : ℕ) * (f j).sum := by
  unfold cdkSum
  have := map_sum (Multiset.sumAddMonoidHom : Multiset ℂ →+ ℂ)
    (fun j : Fin p => (f j).map (fun x => ζp ^ (j : ℕ) * x)) Finset.univ
  simp only [Multiset.coe_sumAddMonoidHom] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.sum_map_mul_left, Multiset.map_id']

/-- Existence of the decomposition `s = ∑ ζp^j f_j` with terms of `f_j` in `μ_m`. -/
private lemma decomp (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p) (s : Multiset ℂ) (hs : ∀ z ∈ s, z ^ (p * m) = 1) :
    ∃ f : Fin p → Multiset ℂ, (∀ j, ∀ x ∈ f j, x ^ m = 1) ∧ cdkSum p ζp f = s := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hζne : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  have hex : ∀ z ∈ s, ∃ j : Fin p, ∃ w : ℂ, w ^ m = 1 ∧ z = ζp ^ (j : ℕ) * w :=
    fun z hz => coset_exists p m hp hpm hm ζp hζp z (hs z hz)
  choose! cls w hw hz using hex
  refine ⟨fun j => (s.filter (fun z => cls z = j)).map (fun z => (ζp ^ (j : ℕ))⁻¹ * z), ?_, ?_⟩
  · intro j x hx
    simp only [Multiset.mem_map, Multiset.mem_filter] at hx
    obtain ⟨z, ⟨hzs, hzj⟩, rfl⟩ := hx
    have h2 := hz z hzs
    rw [hzj] at h2
    have hne : ζp ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hζne
    have e : (ζp ^ (j : ℕ))⁻¹ * z = w z := by
      rw [inv_mul_eq_iff_eq_mul₀ hne]; exact h2
    rw [e]; exact hw z hzs
  · unfold cdkSum
    conv_rhs => rw [← fiber_partition p cls s]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (s.filter (fun z => cls z = j))]
    refine Multiset.map_congr rfl fun z _ => ?_
    have hne : ζp ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hζne
    simp [hne]

/-- If some subsidiary sum is empty, the whole minimal sum lies in `μ_m`. -/
private lemma empty_case (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p) (s : Multiset ℂ) (hs : IsMinimalVanishing s)
    (h1 : (1 : ℂ) ∈ s) (f : Fin p → Multiset ℂ) (hf : ∀ j, ∀ x ∈ f j, x ^ m = 1)
    (hsum : cdkSum p ζp f = s) (j0 : Fin p) (hj0 : f j0 = 0) : ∀ z ∈ s, z ^ m = 1 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hζne : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζm, hζm⟩ : ∃ ζm : ℂ, IsPrimitiveRoot ζm m := ⟨_, Complex.isPrimitiveRoot_exp m hm.ne'⟩
  have hmem : ∀ j, (f j).sum ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) := by
    intro j
    apply multiset_sum_mem
    intro x hx
    obtain ⟨k, -, rfl⟩ := hζm.eq_pow_of_pow_eq_one (hf j x hx)
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k
  have hvan : ∑ j : Fin p, ζp ^ (j : ℕ) * (f j).sum = 0 := by
    rw [← cdk_val, hsum]; exact hs.2.2.1
  have hall := (cdk_prop23_vanish' p m hp hpm hm ζp ζm hζp hζm (fun j => (f j).sum) hmem).1 hvan
  have h0 : ∀ j, (f j).sum = 0 := fun j => (hall j j0).trans (by rw [hj0]; simp)
  set G : Fin p → Multiset ℂ := fun j => (f j).map (fun x => ζp ^ (j : ℕ) * x) with hG
  have hGle : ∀ j, G j ≤ s := by
    intro j
    rw [← hsum]
    exact Finset.single_le_sum (f := G) (fun i _ => Multiset.zero_le _) (Finset.mem_univ j)
  have hGsum : ∀ j, (G j).sum = 0 := by
    intro j
    show (Multiset.map _ (f j)).sum = 0
    rw [Multiset.sum_map_mul_left, Multiset.map_id', h0 j, mul_zero]
  have h1' : (1 : ℂ) ∈ cdkSum p ζp f := by rw [hsum]; exact h1
  unfold cdkSum at h1'
  obtain ⟨j1, -, hj1⟩ := Multiset.mem_sum.1 h1'
  have hj1G : (1 : ℂ) ∈ G j1 := hj1
  have hG1 : G j1 = s := by
    by_contra hne
    exact hs.2.2.2 (G j1) (hGle j1) (fun h => by rw [h] at hj1G; simp at hj1G) hne (hGsum j1)
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  obtain ⟨x1, hx1, hx1e⟩ := Multiset.mem_map.1 hj1
  have hp1 : (ζp ^ (j1 : ℕ)) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζp.pow_eq_one, one_pow]
  have hm1 : (ζp ^ (j1 : ℕ)) ^ m = 1 := by
    have := congrArg (· ^ m) hx1e
    simp only [mul_pow, one_pow, hf j1 x1 hx1, mul_one] at this
    exact this
  have hg1 : ζp ^ (j1 : ℕ) = 1 := by
    have := pow_gcd_eq_one.2 ⟨hp1, hm1⟩
    rwa [hcop, pow_one] at this
  intro z hz
  rw [← hG1] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  rw [hg1, one_mul]
  exact hf j1 x hx

/-- All subsidiary sums nonempty: rotate to put `1` in a least-weight `f₀`. -/
private lemma rotate_case (p m M : ℕ) (hp : p.Prime) (hm : 0 < m) (hmM : m ∣ M)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p) (s : Multiset ℂ)
    (f : Fin p → Multiset ℂ) (hf : ∀ j, ∀ x ∈ f j, x ^ m = 1)
    (hne : ∀ j, f j ≠ 0) (hsum : cdkSum p ζp f = s) :
    ∃ f' : Fin p → Multiset ℂ,
      (∀ j, ∀ z ∈ f' j, z ^ M = 1) ∧
      (∀ j : Fin p, (j : ℕ) = 0 →
        (1 : ℂ) ∈ f' j ∧ ∀ k, Multiset.card (f' j) ≤ Multiset.card (f' k)) ∧
      RotEquiv s (cdkSum p ζp f') := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hζne : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  have hy_ne : ∀ j, ∀ x ∈ f j, x ≠ 0 := by
    intro j x hx h
    have := hf j x hx
    rw [h, zero_pow hm.ne'] at this
    exact zero_ne_one this
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (fun j => Multiset.card (f j))
    Finset.univ_nonempty
  obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero (hne j0)
  have hy0ne : y0 ≠ 0 := hy_ne j0 y0 hy0
  refine ⟨fun k => (f (k + j0)).map (fun x => y0⁻¹ * x), ?_, ?_, ?_⟩
  · intro k z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    have h2 : (y0⁻¹ * x) ^ m = 1 := by
      rw [mul_pow, inv_pow, hf _ x hx, hf j0 y0 hy0]; simp
    obtain ⟨d, hd⟩ := hmM
    rw [hd, pow_mul, h2, one_pow]
  · intro j hj
    have : j = 0 := Fin.ext hj
    subst this
    refine ⟨?_, fun k => ?_⟩
    · simp only [zero_add]
      exact Multiset.mem_map.2 ⟨y0, hy0, by simp [hy0ne]⟩
    · simp only [Multiset.card_map, zero_add]
      exact hj0 (k + j0) (Finset.mem_univ _)
  · refine ⟨(ζp ^ (j0 : ℕ) * y0)⁻¹, ⟨p * m, Nat.mul_pos hp.pos hm, ?_⟩, ?_⟩
    · have : (ζp ^ (j0 : ℕ) * y0) ^ (p * m) = (ζp ^ p) ^ ((j0 : ℕ) * m) * (y0 ^ m) ^ p := by ring
      rw [inv_pow, this, hζp.pow_eq_one, hf j0 y0 hy0]; simp
    · rw [← hsum]
      unfold cdkSum
      have hmap := map_sum (Multiset.mapAddMonoidHom (fun x : ℂ => (ζp ^ (j0 : ℕ) * y0)⁻¹ * x))
        (fun j : Fin p => (f j).map (fun x => ζp ^ (j : ℕ) * x)) Finset.univ
      simp only [Multiset.mapAddMonoidHom_apply] at hmap
      rw [hmap]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight j0)
        (fun j : Fin p => ((f j).map (fun x => ζp ^ (j : ℕ) * x)).map
          (fun x => (ζp ^ (j0 : ℕ) * y0)⁻¹ * x)))
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Equiv.coe_addRight, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp]
      have hpow : ζp ^ ((k + j0 : Fin p) : ℕ) = ζp ^ (k : ℕ) * ζp ^ (j0 : ℕ) := by
        rw [Fin.val_add, ← pow_eq_pow_mod _ hζp.pow_eq_one, pow_add]
      rw [hpow]
      have : ζp ^ (j0 : ℕ) ≠ 0 := pow_ne_zero _ hζne
      field_simp

private lemma nf_induct (s : Multiset ℂ) (hs : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s) :
    ∀ n : ℕ, Squarefree n → (∀ q : ℕ, q.Prime → q ∣ n → q ≤ Multiset.card s) →
      (∀ z ∈ s, z ^ n = 1) →
      ∃ p : ℕ, p.Prime ∧ p ≤ Multiset.card s ∧
        ∀ ζp : ℂ, IsPrimitiveRoot ζp p →
          ∃ f : Fin p → Multiset ℂ,
            (∀ j, ∀ z ∈ f j, z ^ primorial (p - 1) = 1) ∧
            (∀ j : Fin p, (j : ℕ) = 0 →
              (1 : ℂ) ∈ f j ∧ ∀ k, Multiset.card (f j) ≤ Multiset.card (f k)) ∧
            RotEquiv s (cdkSum p ζp f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hsq hpr hz
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn1 : n ≠ 1 := by
    intro h
    subst h
    have hall : ∀ z ∈ s, z = 1 := fun z hz' => by simpa using hz z hz'
    have : s = Multiset.replicate (Multiset.card s) 1 := Multiset.eq_replicate_card.2 hall
    have hsum := hs.2.2.1
    rw [this] at hsum
    simp at hsum
    exact hs.2.1 hsum
  have hn : 1 < n := by omega
  obtain ⟨p, hpP, hpn, hmax⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hn
    refine ⟨n.primeFactors.max' hne, ?_, ?_, ?_⟩
    · exact (Nat.mem_primeFactors.1 (Finset.max'_mem _ hne)).1
    · exact (Nat.mem_primeFactors.1 (Finset.max'_mem _ hne)).2.1
    · intro q hq hqn
      exact Finset.le_max' _ q (Nat.mem_primeFactors.2 ⟨hq, hqn, hn0⟩)
  obtain ⟨m, hm⟩ := hpn
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; exact absurd hm hn0
    · exact h
  have hpm : ¬ p ∣ m := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    have : p * p ∣ n := ⟨c, by rw [hm, hc, mul_assoc]⟩
    have hu := hsq p this
    exact hpP.one_lt.ne' (Nat.isUnit_iff.1 hu)
  have hmsq : Squarefree m := by
    rw [hm] at hsq; exact hsq.of_mul_right
  have hmlt : m < n := by rw [hm]; nlinarith [hpP.two_le]
  have hmprime : ∀ q : ℕ, q.Prime → q ∣ m → q < p := by
    intro q hq hqm
    have hqn : q ∣ n := by rw [hm]; exact Dvd.dvd.mul_left hqm p
    have := hmax q hq hqn
    rcases this.lt_or_eq with h | h
    · exact h
    · subst h; exact absurd hqm hpm
  have hmM : m ∣ primorial (p - 1) := dvd_primorial m p hmsq hmprime
  by_cases hμ : ∀ z ∈ s, z ^ m = 1
  · exact ih m hmlt hmsq (fun q hq hqm => hpr q hq (by rw [hm]; exact Dvd.dvd.mul_left hqm p)) hμ
  · refine ⟨p, hpP, hpr p hpP (by rw [hm]; exact dvd_mul_right p m), fun ζp hζp => ?_⟩
    obtain ⟨f, hf, hsum⟩ := decomp p m hpP hpm hmpos ζp hζp s (by rw [← hm]; exact hz)
    have hne : ∀ j, f j ≠ 0 := by
      intro j hj
      exact hμ (empty_case p m hpP hpm hmpos ζp hζp s hs h1 f hf hsum j hj)
    exact rotate_case p m _ hpP hmpos hmM ζp hζp s f hf hne hsum

theorem normal_form' (s : Multiset ℂ) (hs : IsMinimalVanishing s) :
    ∃ p : ℕ, p.Prime ∧ p ≤ Multiset.card s ∧
      ∀ ζp : ℂ, IsPrimitiveRoot ζp p →
        ∃ f : Fin p → Multiset ℂ,
          (∀ j, ∀ z ∈ f j, z ^ primorial (p - 1) = 1) ∧
          (∀ j : Fin p, (j : ℕ) = 0 →
            (1 : ℂ) ∈ f j ∧ ∀ k, Multiset.card (f j) ≤ Multiset.card (f k)) ∧
          RotEquiv s (cdkSum p ζp f) := by
  obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hs.2.1
  obtain ⟨hmin, h1⟩ := rotate_min s hs z0 hz0
  set s0 := s.map (fun x => z0⁻¹ * x) with hs0
  have hcard : Multiset.card s0 = Multiset.card s := by simp [hs0]
  obtain ⟨n, hsq, hpr, hz⟩ := mann_reduction' s0 hmin h1
  obtain ⟨p, hp, hpc, hrest⟩ := nf_induct s0 hmin h1 n hsq hpr hz
  refine ⟨p, hp, hcard ▸ hpc, fun ζp hζp => ?_⟩
  obtain ⟨f, hf1, hf2, c, hc, hcs⟩ := hrest ζp hζp
  refine ⟨f, hf1, hf2, c * z0⁻¹, ?_, ?_⟩
  · obtain ⟨a, ha, hca⟩ := hc
    obtain ⟨k, hk, hzk⟩ := hs.1 z0 hz0
    refine ⟨a * k, Nat.mul_pos ha hk, ?_⟩
    rw [mul_pow, inv_pow, pow_mul, hca, one_pow, mul_comm a k, pow_mul, hzk, one_pow]
    simp
  · rw [hcs, hs0, Multiset.map_map]
    exact Multiset.map_congr rfl (fun x _ => by simp [mul_assoc])

end VanishingSums

#print axioms VanishingSums.normal_form'
