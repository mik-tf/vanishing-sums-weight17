import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T12

/-!
# M3/M4, item T7a: the toolkit for the completeness proof
(`research/vanishing-sums/t7-strategy.md`, Section 2.1 and Section 5.5, brief 1)

* discrete logarithm `lg` and exponent list `ex` of a multiset of `N`-th roots of unity;
* rotation lemmas, `minimal_card_two`, `weight_two_class`, `normal_form_p_ne_two`;
* the prime data of `Cert.lean` at `PR17`, `N17` (`mpOf`, `NmOf`, `NMOf`);
* `msVec_eq_iff` (equal tensor vectors iff equal values) and `rot_mu`.

`PR17` is defined here (namespace `VanishingSums.Search`, next to `mpOf`).
-/

namespace VanishingSums

open Complex

/-! ## Discrete logarithm -/

open Classical in
/-- The exponent `k < N` with `ζ ^ k = z` (least one), `0` if there is none. -/
noncomputable def lg (ζ : ℂ) (N : ℕ) (z : ℂ) : ℕ :=
  if h : ∃ k, k < N ∧ ζ ^ k = z then Nat.find h else 0

/-- Exponent list of a multiset of `N`-th roots of unity (in some order). -/
noncomputable def ex (ζ : ℂ) (N : ℕ) (s : Multiset ℂ) : List ℕ := (s.map (lg ζ N)).toList

theorem lg_lt {ζ : ℂ} {N : ℕ} (hN : 0 < N) (z : ℂ) : lg ζ N z < N := by
  unfold lg
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact hN

theorem pow_lg {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1) :
    ζ ^ lg ζ N z = z := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, hi, hiz⟩ := hζ.eq_pow_of_pow_eq_one hz
  have h : ∃ k, k < N ∧ ζ ^ k = z := ⟨i, hi, hiz⟩
  unfold lg
  rw [dif_pos h]
  exact (Nat.find_spec h).2

theorem lg_pow {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {x : ℕ} (hx : x < N) :
    lg ζ N (ζ ^ x) = x := by
  have h : ∃ k, k < N ∧ ζ ^ k = ζ ^ x := ⟨x, hx, rfl⟩
  unfold lg
  rw [dif_pos h]
  exact hζ.pow_inj (Nat.find_spec h).1 hx (Nat.find_spec h).2

theorem lg_neg {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (h2 : 2 ∣ N) {z : ℂ}
    (hz : z ^ N = 1) : lg ζ N (-z) = (lg ζ N z + N / 2) % N := by
  have hNN : N = N / 2 * 2 := (Nat.div_mul_cancel h2).symm
  have hhalf : ζ ^ (N / 2) = -1 := (hζ.pow hN hNN).eq_neg_one_of_two_right
  have hz' := pow_lg hζ hN hz
  have : -z = ζ ^ ((lg ζ N z + N / 2) % N) := by
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add, hz', hhalf]
    ring
  rw [this]
  exact lg_pow hζ (Nat.mod_lt _ hN)

theorem dvd_lg {ζ : ℂ} {N Nm m : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N = Nm * m) (hm : 0 < m)
    {z : ℂ} (hz : z ^ m = 1) : Nm ∣ lg ζ N z := by
  rcases Nat.eq_zero_or_pos Nm with h0 | hNm
  · subst h0
    have : N = 0 := by simpa using hN
    subst this
    unfold lg
    split_ifs with h
    · exact absurd (Nat.find_spec h).1 (by omega)
    · exact dvd_zero _
  · have hNpos : 0 < N := hN ▸ Nat.mul_pos hNm hm
    have hprim : IsPrimitiveRoot (ζ ^ Nm) m := hζ.pow hNpos hN
    haveI : NeZero m := ⟨hm.ne'⟩
    obtain ⟨i, hi, hiz⟩ := hprim.eq_pow_of_pow_eq_one hz
    have hlt : Nm * i < N := by rw [hN]; exact Nat.mul_lt_mul_of_pos_left hi hNm
    have : z = ζ ^ (Nm * i) := by rw [pow_mul]; exact hiz.symm
    rw [this, lg_pow hζ hlt]
    exact Dvd.intro _ rfl

theorem ofExps_ex {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) {s : Multiset ℂ}
    (hs : ∀ z ∈ s, z ^ N = 1) : ofExps ζ (ex ζ N s) = s := by
  unfold ofExps ex
  rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  intro z hz
  exact pow_lg hζ hN (hs z hz)

theorem ex_add (ζ : ℂ) (N : ℕ) (s t : Multiset ℂ) :
    (ex ζ N (s + t)).Perm (ex ζ N s ++ ex ζ N t) := by
  rw [← Multiset.coe_eq_coe]
  simp only [ex]
  rw [Multiset.map_add, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
    Multiset.coe_toList]

theorem ex_ofExps {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {l : List ℕ}
    (hl : ∀ x ∈ l, x < N) : (ex ζ N (ofExps ζ l)).Perm l := by
  rw [← Multiset.coe_eq_coe]
  unfold ex ofExps
  rw [Multiset.map_coe, Multiset.coe_toList, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  exact lg_pow hζ (hl x hx)

theorem ofExps_perm (ζ : ℂ) {l l' : List ℕ} (h : l.Perm l') : ofExps ζ l = ofExps ζ l' := by
  unfold ofExps
  exact Multiset.coe_eq_coe.2 (h.map _)

/-! ## Rotations and minimality -/

theorem isRootOfUnity_one : IsRootOfUnity 1 := ⟨1, one_pos, by simp⟩

theorem isRootOfUnity_mul {x y : ℂ} (hx : IsRootOfUnity x) (hy : IsRootOfUnity y) :
    IsRootOfUnity (x * y) := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [mul_pow, pow_mul, hxn, one_pow, mul_comm n m, pow_mul, hym, one_pow, one_mul]

theorem isRootOfUnity_ne_zero {x : ℂ} (hx : IsRootOfUnity x) : x ≠ 0 := by
  obtain ⟨n, hn, hxn⟩ := hx
  rintro rfl
  rw [zero_pow hn.ne'] at hxn
  exact zero_ne_one hxn

theorem isRootOfUnity_inv {x : ℂ} (hx : IsRootOfUnity x) : IsRootOfUnity x⁻¹ := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [inv_pow, hxn, inv_one]⟩

theorem rotEquiv_refl (s : Multiset ℂ) : RotEquiv s s :=
  ⟨1, isRootOfUnity_one, by simp⟩

theorem rotEquiv_symm {s t : Multiset ℂ} : RotEquiv s t → RotEquiv t s := by
  rintro ⟨z, hz, rfl⟩
  refine ⟨z⁻¹, isRootOfUnity_inv hz, ?_⟩
  have hz0 := isRootOfUnity_ne_zero hz
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  intro x _
  simp [hz0]

theorem rotEquiv_trans {s t u : Multiset ℂ} : RotEquiv s t → RotEquiv t u → RotEquiv s u := by
  rintro ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩
  refine ⟨y * z, isRootOfUnity_mul hy hz, ?_⟩
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  simp [mul_assoc]

theorem card_of_rotEquiv {s t : Multiset ℂ} : RotEquiv s t → Multiset.card t = Multiset.card s := by
  rintro ⟨z, _, rfl⟩
  simp

theorem minimal_of_rotEquiv {s t : Multiset ℂ} (hs : IsMinimalVanishing s) (h : RotEquiv s t) :
    IsMinimalVanishing t := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨hso, hne, hsum, hmin⟩ := hs
  have hz0 := isRootOfUnity_ne_zero hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact isRootOfUnity_mul hz (hso x hx)
  · intro h0
    apply hne
    simpa using h0
  · rw [Multiset.sum_map_mul_left]; simp [hsum]
  · intro t' hle ht0 hts hsum'
    set u := t'.map (fun x => z⁻¹ * x) with hu
    have hmap : ∀ m : Multiset ℂ, (m.map (fun x => z * x)).map (fun x => z⁻¹ * x) = m := by
      intro m
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id m]
      apply Multiset.map_congr rfl
      intro x _
      simp [hz0]
    have hmap' : ∀ m : Multiset ℂ, (m.map (fun x => z⁻¹ * x)).map (fun x => z * x) = m := by
      intro m
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id m]
      apply Multiset.map_congr rfl
      intro x _
      simp [hz0]
    have hule : u ≤ s := by
      have := Multiset.map_le_map (f := fun x => z⁻¹ * x) hle
      rwa [hmap] at this
    have hu0 : u ≠ 0 := by
      intro h0
      apply ht0
      have : u.map (fun x => z * x) = t' := hmap' t'
      rw [← this, h0]; simp
    have hus : u ≠ s := by
      intro h0
      apply hts
      rw [← hmap' t']
      show u.map (fun x => z * x) = s.map (fun x => z * x)
      rw [h0]
    apply hmin u hule hu0 hus
    have e : u.sum = z⁻¹ * t'.sum := by
      rw [hu, Multiset.sum_map_mul_left, Multiset.map_id']
    rw [e, hsum', mul_zero]

theorem minimal_card_two {s : Multiset ℂ} (hs : IsMinimalVanishing s) :
    2 ≤ Multiset.card s := by
  obtain ⟨hso, hne, hsum, -⟩ := hs
  by_contra hlt
  have hpos : 0 < Multiset.card s := Multiset.card_pos.2 hne
  have h1 : Multiset.card s = 1 := by omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
  have ha := isRootOfUnity_ne_zero (hso a (by simp))
  simp at hsum
  exact ha hsum

theorem weight_two_class (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) {s : Multiset ℂ}
    (hs : IsMinimalVanishing s) (h2 : Multiset.card s = 2) :
    RotEquiv (ofExps ζ [0, N17 / 2]) s := by
  obtain ⟨hso, -, hsum, -⟩ := hs
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h2
  have hb : b = -a := by
    simp at hsum
    linear_combination hsum
  have hN : N17 = N17 / 2 * 2 := by unfold N17; norm_num
  have hhalf : ζ ^ (N17 / 2) = -1 :=
    (hζ.pow (by unfold N17; norm_num) hN).eq_neg_one_of_two_right
  refine ⟨a, hso a (by simp), ?_⟩
  unfold ofExps
  simp [hhalf, hb]
  rfl

/-- Minimal sums of weight at least 3 are never a rotation of `∑_{j<2} (-1)^j f_j` with all terms
of the `f j` equal to `1` (the case `p = 2` of the normal form, `primorial 1 = 1`). -/
theorem normal_form_p_ne_two {s : Multiset ℂ} (hs : IsMinimalVanishing s)
    (h3 : 3 ≤ Multiset.card s) (f : Fin 2 → Multiset ℂ)
    (hf : ∀ j, ∀ z ∈ f j, z ^ primorial 1 = 1)
    (hrot : RotEquiv s (cdkSum 2 (-1) f)) : False := by
  have hT := minimal_of_rotEquiv hs hrot
  have hcard := card_of_rotEquiv hrot
  have hp1 : primorial 1 = 1 := by decide
  have hf1 : ∀ j, f j = Multiset.replicate (Multiset.card (f j)) 1 := fun j =>
    Multiset.eq_replicate.2 ⟨rfl, fun b hb => by simpa [hp1] using hf j b hb⟩
  obtain ⟨a, ha⟩ : ∃ a, f 0 = Multiset.replicate a 1 := ⟨_, hf1 0⟩
  obtain ⟨b, hb⟩ : ∃ b, f 1 = Multiset.replicate b 1 := ⟨_, hf1 1⟩
  have hT' : cdkSum 2 (-1) f = Multiset.replicate a 1 + Multiset.replicate b (-1) := by
    unfold cdkSum
    rw [Fin.sum_univ_two, ha, hb]
    simp [Multiset.map_replicate]
  rw [hT'] at hT hcard
  simp only [Multiset.card_add, Multiset.card_replicate] at hcard
  obtain ⟨-, -, hsum, hmin⟩ := hT
  rcases Nat.eq_zero_or_pos a with h0 | hapos
  · subst h0
    have hb0 : (b : ℂ) = 0 := by simpa using hsum
    have : b = 0 := by exact_mod_cast hb0
    omega
  rcases Nat.eq_zero_or_pos b with h0 | hbpos
  · subst h0
    have ha0 : (a : ℂ) = 0 := by simpa using hsum
    have : a = 0 := by exact_mod_cast ha0
    omega
  have hle : Multiset.replicate 1 (1 : ℂ) + Multiset.replicate 1 (-1)
      ≤ Multiset.replicate a 1 + Multiset.replicate b (-1) :=
    add_le_add (Multiset.replicate_le_replicate _ |>.2 hapos)
      (Multiset.replicate_le_replicate _ |>.2 hbpos)
  refine hmin _ hle ?_ ?_ ?_
  · intro h; have := congrArg Multiset.card h; simp at this
  · intro h; have := congrArg Multiset.card h; simp at this; omega
  · simp

end VanishingSums

/-! ## Prime data at `PR17`, `N17` -/

namespace VanishingSums.Search

/-- The primes up to 17. -/
def PR17 : List Nat := [2, 3, 5, 7, 11, 13, 17]

theorem mem_PR17_cases {p : Nat} (hp : p ∈ PR17) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
  simpa [PR17] using hp

theorem mpOf_eq_prod (PR : List Nat) (p : Nat) : mpOf PR p = (qsOf PR p).prod := by
  unfold mpOf
  exact (List.prod_eq_foldl).symm

theorem mpOf_eq {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) : mpOf PR17 p = primorial (p - 1) := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide +kernel

theorem mpOf_even {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) : mpOf PR17 p % 2 = 0 := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide

theorem N17_eq_mul {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) :
    N17 = N17 / mpOf PR17 p * mpOf PR17 p := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide

theorem N17_eq_NmOf_mul {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) :
    N17 = NmOf N17 PR17 p * mpOf PR17 p := N17_eq_mul hp h3

theorem N17_eq_shift {p : Nat} (hp : p ∈ PR17) : N17 = N17 / p * p := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem NMOf_eq_NmOf {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) :
    NMOf N17 PR17 p = NmOf N17 PR17 p := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide

theorem N17_div_NMOf {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) :
    N17 / NMOf N17 PR17 p = mpOf PR17 p := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide

/-- `ζ^(N17 / 2)` shifts by a multiple of `Nm`: `Nm ∣ N17 / 2` since `mpOf` is even. -/
theorem NmOf_dvd_half {p : Nat} (hp : p ∈ PR17) (h3 : 3 ≤ p) :
    NmOf N17 PR17 p ∣ N17 / 2 := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide

theorem prime_mem_PR17 {p : Nat} (hp : p.Prime) (h : p ≤ 17) : p ∈ PR17 := by
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

theorem qs_props {p : Nat} :
    (PR17.filter (· < p)).Nodup ∧ ∀ q ∈ PR17.filter (· < p), q.Prime := by
  refine ⟨?_, ?_⟩
  · exact List.Nodup.filter _ (by decide)
  · intro q hq
    rw [List.mem_filter] at hq
    rcases mem_PR17_cases hq.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem qsOf_props {p : Nat} : (qsOf PR17 p).Nodup ∧ ∀ q ∈ qsOf PR17 p, q.Prime := qs_props

end VanishingSums.Search

/-! ## `msVec_eq_iff` and `rot_mu` -/

namespace VanishingSums.Search

theorem msVec_length (qs : List Nat) (step : Nat) (S : List Nat) :
    (msVec qs step S).length = dimOf qs := by
  unfold msVec
  have : ∀ (S : List Nat) (acc : List Int), acc.length = dimOf qs →
      (S.foldl (fun acc x => vadd acc (evec qs step x)) acc).length = dimOf qs := by
    intro S
    induction S with
    | nil => intro acc h; simpa using h
    | cons x S ih =>
      intro acc h
      apply ih
      rw [vadd_length, h, evec_length]; simp
  exact this S _ (by simp)

theorem dot_neg_vec : ∀ (u : List Int) (b : List ℂ), dot (u.map fun z => -z) b = - dot u b
  | [], b => by simp [dot]
  | z :: u, [] => by simp [dot]
  | z :: u, c :: b => by
    rw [List.map_cons, dot_cons, dot_cons, dot_neg_vec u b]
    push_cast; ring

theorem msVec_eq_iff (qs : List Nat) (hnd : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime)
    (step : Nat) (hstep : 0 < step) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (step * qs.prod))
    (S T : List Nat) (hS : ∀ x ∈ S, step ∣ x) (hT : ∀ x ∈ T, step ∣ x) :
    msVec qs step S = msVec qs step T ↔
      (S.map fun x => ζ ^ x).sum = (T.map fun x => ζ ^ x).sum := by
  have hpos : 0 < qs.prod := List.prod_pos (fun a ha => (hp a ha).pos)
  have hZ : IsPrimitiveRoot (ζ ^ step) qs.prod := hζ.pow (Nat.mul_pos hstep hpos) rfl
  obtain ⟨ω, hω, hprod⟩ := exists_omega qs hnd hp (ζ ^ step) hZ
  have hval : ∀ (U : List Nat), (∀ x ∈ U, step ∣ x) →
      ev ω qs (msVec qs step U) = (U.map fun x => ζ ^ x).sum := by
    intro U hU
    rw [ev_msVec ω qs hp hω]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [hprod, ← pow_mul, Nat.mul_div_cancel' (hU x hx)]
  have hla := msVec_length qs step S
  have hlb := msVec_length qs step T
  constructor
  · intro h
    rw [← hval S hS, ← hval T hT, h]
  · intro h
    have hev : ev ω qs (msVec qs step S) = ev ω qs (msVec qs step T) := by
      rw [hval S hS, hval T hT, h]
    have hu : ev ω qs (vadd (msVec qs step S) ((msVec qs step T).map fun z => -z)) = 0 := by
      unfold ev
      rw [dot_vadd _ _ _ (by rw [hla, basisR_length]) (by simp [hlb, basisR_length]),
        dot_neg_vec]
      unfold ev at hev
      rw [hev]; ring
    have hlen : (vadd (msVec qs step S) ((msVec qs step T).map fun z => -z)).length
        = dimOf qs := by
      rw [vadd_length]; simp [hla, hlb]
    have hz := (ev_zero_iff ω qs hnd hp hω (ζ ^ step) hZ _ hlen).2 hu
    rw [isZ_iff] at hz
    apply List.ext_getElem (hla.trans hlb.symm)
    intro i h1 h2
    have hi : i < (vadd (msVec qs step S) ((msVec qs step T).map fun z => -z)).length := by
      rw [hlen]; omega
    have := hz _ (List.getElem_mem hi)
    simp only [vadd, List.getElem_zipWith, List.getElem_map] at this
    omega

end VanishingSums.Search

namespace VanishingSums

open Search

/-- A listed class `S` (containing the exponent `0`) that is a rotation of a sum inside `μ_M`
has all its exponents divisible by `N17 / M`. -/
theorem rot_mu (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) {M : ℕ} (hM : M ∣ N17) {S : List ℕ}
    (hS0 : 0 ∈ S) (hS : ∀ x ∈ S, x < N17) {Y : Multiset ℂ} (hY : ∀ z ∈ Y, z ^ M = 1)
    (hrot : RotEquiv (ofExps ζ S) Y) : ∀ x ∈ S, N17 / M ∣ x := by
  obtain ⟨c, hc, rfl⟩ := hrot
  intro x hx
  have hmem : ∀ y ∈ S, c * ζ ^ y ∈ (ofExps ζ S).map (fun x => c * x) := by
    intro y hy
    refine Multiset.mem_map.2 ⟨ζ ^ y, ?_, rfl⟩
    unfold ofExps
    rw [Multiset.mem_coe]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  have hc1 : c ^ M = 1 := by simpa using hY _ (hmem 0 hS0)
  have h1 := hY _ (hmem x hx)
  rw [mul_pow, hc1, one_mul, ← pow_mul] at h1
  have h2 : N17 ∣ x * M := (hζ.pow_eq_one_iff_dvd _).1 h1
  obtain ⟨k, hk⟩ := h2
  obtain ⟨m, hm⟩ := hM
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; unfold N17 at hm; omega
    · exact h
  have hdiv : N17 / M = m := by rw [hm, Nat.mul_div_cancel_left _ hMpos]
  have : x * M = (m * k) * M := by rw [hk, hm]; ring
  rw [hdiv]
  exact ⟨k, Nat.eq_of_mul_eq_mul_right hMpos this⟩

#print axioms lg_lt
#print axioms pow_lg
#print axioms lg_pow
#print axioms lg_neg
#print axioms dvd_lg
#print axioms ofExps_ex
#print axioms ex_add
#print axioms ex_ofExps
#print axioms ofExps_perm
#print axioms rotEquiv_trans
#print axioms minimal_of_rotEquiv
#print axioms minimal_card_two
#print axioms weight_two_class
#print axioms normal_form_p_ne_two
#print axioms Search.mpOf_eq
#print axioms Search.mpOf_even
#print axioms Search.N17_eq_mul
#print axioms Search.N17_eq_shift
#print axioms Search.NMOf_eq_NmOf
#print axioms Search.N17_div_NMOf
#print axioms Search.NmOf_dvd_half
#print axioms Search.prime_mem_PR17
#print axioms Search.qs_props
#print axioms Search.msVec_eq_iff
#print axioms rot_mu

end VanishingSums
