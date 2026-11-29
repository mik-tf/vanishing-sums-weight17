import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Reduction

/-!
# M3, lemmas T1 and T2 (`research/vanishing-sums/m3-design.md`, Section 3)

* T2 (`subRows_spec`, `hasVP_iff`, `properKeys_spec`): the rows of `subRows` are exactly the
  `(msVec t, |t|)` of sub-multisets `t` of `S`. Holds for every list `S` (sortedness is only for
  efficiency).
* T1 (second half of the file): the tensor-basis zero test is correct, by P1 applied prime by prime.
-/

namespace VanishingSums.Search

open scoped List

/-! ## Vectors -/

theorem vadd_rcomm (a b c : List Int) : vadd (vadd a b) c = vadd (vadd a c) b := by
  apply List.ext_getElem
  · simp only [vadd, List.length_zipWith]; omega
  · intro i h1 h2
    simp only [vadd, List.getElem_zipWith]
    exact add_right_comm _ _ _

theorem kron_length {α : Type} [Mul α] (u v : List α) :
    (kron u v).length = u.length * v.length := by
  induction u with
  | nil => simp [kron]
  | cons a u ih =>
    simp only [kron, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih]; simp [Nat.succ_mul, Nat.add_comm]

theorem dimOf_foldl (qs : List Nat) (d0 : Nat) :
    qs.foldl (fun d q => d * (q - 1)) d0 = d0 * dimOf qs := by
  induction qs generalizing d0 with
  | nil => simp [dimOf]
  | cons q qs ih =>
    simp only [List.foldl_cons, dimOf] at ih ⊢
    rw [ih, ih (1 * (q - 1))]; ring

theorem dimOf_cons (q : Nat) (qs : List Nat) : dimOf (q :: qs) = (q - 1) * dimOf qs := by
  simp only [dimOf, List.foldl_cons]
  rw [dimOf_foldl]; simp [dimOf]

theorem unitVec_length (q c : Nat) : (unitVec q c).length = q - 1 := by simp [unitVec]

theorem evec_foldl_length (qs : List Nat) (step x : Nat) (v0 : List Int) :
    (qs.foldl (fun v q => kron v (unitVec q ((x / step) % q))) v0).length
      = v0.length * dimOf qs := by
  induction qs generalizing v0 with
  | nil => simp [dimOf]
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rw [ih, kron_length, unitVec_length, dimOf_cons]; ring

theorem evec_length (qs : List Nat) (step x : Nat) : (evec qs step x).length = dimOf qs := by
  simp [evec, evec_foldl_length]

/-! ## T2 -/

theorem groupC_flat (S : List Nat) :
    (groupC S).flatMap (fun xc => List.replicate xc.2 xc.1) = S := by
  induction S with
  | nil => simp [groupC]
  | cons x xs ih =>
    simp only [groupC]
    cases h : groupC xs with
    | nil =>
      rw [h] at ih
      simp at ih
      subst ih
      simp
    | cons hd r =>
      obtain ⟨y, c⟩ := hd
      rw [h] at ih
      by_cases hxy : x = y
      · subst hxy
        simp [List.replicate_succ] at ih ⊢
        exact ih
      · simp [hxy] at ih ⊢
        exact ih

theorem fold_rep (qs : List Nat) (step x a : Nat) (r0 : List Int)
    (hr : r0.length = dimOf qs) :
    (List.replicate a x).foldl (fun acc y => vadd acc (evec qs step y)) r0
      = vadd r0 ((evec qs step x).map ((a : Int) * ·)) := by
  induction a with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil]
    apply List.ext_getElem
    · simp [vadd, evec_length, hr]
    · intro i h1 h2
      simp [vadd]
  | succ a ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    apply List.ext_getElem
    · simp [vadd, evec_length, hr]
    · intro i h1 h2
      simp [vadd]
      ring

theorem subperm_rep_append (x : Nat) (B : List Nat) (c : Nat) :
    ∀ t : List Nat, t <+~ List.replicate c x ++ B →
      ∃ a, a ≤ c ∧ ∃ l2, t ~ List.replicate a x ++ l2 ∧ l2 <+~ B := by
  induction c with
  | zero => intro t ht; exact ⟨0, le_refl _, t, by simpa using List.Perm.refl t, by simpa using ht⟩
  | succ c ih =>
    intro t ht
    rw [List.replicate_succ, List.cons_append] at ht
    by_cases hx : x ∈ t
    · have hp := List.perm_cons_erase hx
      have h2 : t.erase x <+~ List.replicate c x ++ B :=
        (List.subperm_cons x).1 (hp.symm.subperm.trans ht)
      obtain ⟨a, ha, l2, hp2, hs⟩ := ih _ h2
      exact ⟨a + 1, by omega, l2, by
        rw [List.replicate_succ, List.cons_append]
        exact hp.trans (hp2.cons x), hs⟩
    · have h2 : t <+~ List.replicate c x ++ B := by
        rw [List.subperm_iff_count] at ht ⊢
        intro b
        have := ht b
        by_cases hb : b = x
        · subst hb; have : List.count b t = 0 := List.count_eq_zero.2 hx
          omega
        · have hb' : ¬ x = b := fun h => hb h.symm
          simpa [List.count_cons, hb, hb'] using this
      obtain ⟨a, ha, l2, hp2, hs⟩ := ih _ h2
      exact ⟨a, by omega, l2, hp2, hs⟩

theorem foldl_rows_mem (qs : List Nat) (step : Nat) (G : List (Nat × Nat))
    (rows : List (List Int × Nat)) (hr : ∀ rs ∈ rows, rs.1.length = dimOf qs) (r : List Int)
    (k : Nat) :
    (r, k) ∈ G.foldl (fun rows xc =>
        let ev := evec qs step xc.1
        rows.flatMap fun rs =>
          (List.range (xc.2 + 1)).map fun (t : Nat) =>
            (vadd rs.1 (ev.map ((t : Int) * ·)), rs.2 + t)) rows
      ↔ ∃ r0 k0, (r0, k0) ∈ rows ∧ ∃ t : List Nat,
          t <+~ G.flatMap (fun xc => List.replicate xc.2 xc.1) ∧ k = k0 + t.length ∧
          r = t.foldl (fun acc y => vadd acc (evec qs step y)) r0 := by
  induction G generalizing rows with
  | nil =>
    simp only [List.foldl_nil, List.flatMap_nil]
    constructor
    · intro h; exact ⟨r, k, h, [], List.Subperm.refl _, by simp, by simp⟩
    · rintro ⟨r0, k0, h0, t, ht, hk, hrr⟩
      have : t = [] := List.subperm_nil.1 ht
      subst this
      simp at hk hrr
      subst hk; subst hrr; exact h0
  | cons g G ih =>
    obtain ⟨x, c⟩ := g
    simp only [List.foldl_cons]
    rw [ih]
    · constructor
      · rintro ⟨r1, k1, h1, t', ht', hk, hrr⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h1
        obtain ⟨⟨r0, k0⟩, h0, a, ha, hh⟩ := h1
        simp only [Prod.mk.injEq] at hh
        obtain ⟨hr1, hk1⟩ := hh
        refine ⟨r0, k0, h0, List.replicate a x ++ t', ?_, ?_, ?_⟩
        · rw [List.flatMap_cons]
          exact List.Subperm.append (by
            rw [List.subperm_iff_count] ; intro b
            by_cases hb : b = x
            · subst hb; simp; omega
            · have hb' : ¬ x = b := fun h => hb h.symm
              simp [List.count_replicate, hb']) ht'
        · simp; omega
        · rw [List.foldl_append, fold_rep _ _ _ _ _ (hr _ h0), hr1]; exact hrr
      · rintro ⟨r0, k0, h0, t, ht, hk, hrr⟩
        rw [List.flatMap_cons] at ht
        obtain ⟨a, ha, l2, hp, h2⟩ := subperm_rep_append x _ c t ht
        have hperm := hp.length_eq
        refine ⟨vadd r0 ((evec qs step x).map ((a : Int) * ·)), k0 + a, ?_, l2, h2, ?_, ?_⟩
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨(r0, k0), h0, a, by omega, rfl⟩
        · simp at hperm; omega
        · rw [← fold_rep _ step x _ r0 (hr _ h0), ← List.foldl_append, hrr]
          exact hp.foldl_eq' (fun x _ y _ z => vadd_rcomm _ _ _) r0
    · intro rs hrs
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hrs
      obtain ⟨rs0, h0, a, ha, rfl⟩ := hrs
      simp [vadd, evec_length, hr _ h0]

theorem subRows_spec (qs : List Nat) (step : Nat) (S : List Nat) (r : List Int) (k : Nat) :
    (r, k) ∈ subRows qs step S ↔
      ∃ t : List Nat, t <+~ S ∧ t.length = k ∧ r = msVec qs step t := by
  unfold subRows msVec
  rw [foldl_rows_mem]
  · rw [groupC_flat]
    constructor
    · rintro ⟨r0, k0, h0, t, ht, hk, hrr⟩
      simp at h0
      obtain ⟨rfl, rfl⟩ := h0
      exact ⟨t, ht, by omega, hrr⟩
    · rintro ⟨t, ht, hk, hrr⟩
      exact ⟨_, 0, by simp, t, ht, by omega, hrr⟩
  · intro rs hrs
    simp at hrs
    subst hrs
    simp

theorem hasVP_iff (qs : List Nat) (step : Nat) (S : List Nat) :
    hasVP qs step S = true ↔
      ∃ t : List Nat, t <+~ S ∧ 0 < t.length ∧ t.length < S.length ∧
        isZ (msVec qs step t) = true := by
  unfold hasVP
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r, k⟩, hm, ⟨h1, h2⟩, h3⟩
    obtain ⟨t, ht, hk, hr⟩ := (subRows_spec qs step S r k).1 hm
    subst hk; subst hr
    exact ⟨t, ht, h1, h2, h3⟩
  · rintro ⟨t, ht, h1, h2, h3⟩
    exact ⟨⟨msVec qs step t, t.length⟩, (subRows_spec _ _ _ _ _).2 ⟨t, ht, rfl, rfl⟩,
      ⟨h1, h2⟩, h3⟩

theorem properKeys_spec (qs : List Nat) (step : Nat) (S : List Nat) (r : List Int) :
    r ∈ properKeys qs step S ↔
      ∃ t : List Nat, t <+~ S ∧ 0 < t.length ∧ t.length < S.length ∧ r = msVec qs step t := by
  unfold properKeys
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r', k⟩, ⟨hm, h1, h2⟩, rfl⟩
    obtain ⟨t, ht, hk, hr⟩ := (subRows_spec qs step S r' k).1 hm
    subst hk; subst hr
    exact ⟨t, ht, h1, h2, rfl⟩
  · rintro ⟨t, ht, h1, h2, rfl⟩
    exact ⟨⟨msVec qs step t, t.length⟩,
      ⟨(subRows_spec _ _ _ _ _).2 ⟨t, ht, rfl, rfl⟩, h1, h2⟩, rfl⟩

/-! ## T1: the tensor basis -/

/-- Value of an integer vector against a list of complex basis values. -/
def dot (u : List Int) (b : List ℂ) : ℂ :=
  (List.zipWith (fun (z : Int) (c : ℂ) => (z : ℂ) * c) u b).sum

/-- `1, ω, …, ω^(n-1)`. -/
def pw (ω : ℂ) (n : Nat) : List ℂ := (List.range n).map (fun i => ω ^ i)

/-- The tensor basis `∏ ω_q^{c_q}`, `0 ≤ c_q ≤ q - 2`, first prime slowest. -/
def basisR (ω : Nat → ℂ) : List Nat → List ℂ
  | [] => [1]
  | q :: qs => kron (pw (ω q) (q - 1)) (basisR ω qs)

/-- Recursive form of `evec` (first prime slowest). -/
def evecR : List Nat → Nat → List Int
  | [], _ => [1]
  | q :: qs, k => kron (unitVec q (k % q)) (evecR qs k)

/-- The complex value of a coordinate vector, with `ω q` the root `ω_q`. -/
def ev (ω : Nat → ℂ) (qs : List Nat) (v : List Int) : ℂ := dot v (basisR ω qs)

theorem kron_cons {α : Type} [Mul α] (a : α) (u v : List α) :
    kron (a :: u) v = v.map (a * ·) ++ kron u v := by simp [kron]

theorem kron_append {α : Type} [Mul α] (u u' v : List α) :
    kron (u ++ u') v = kron u v ++ kron u' v := by simp [kron]

theorem kron_one {α : Type} [Monoid α] (u : List α) : kron u [1] = u := by simp [kron]

theorem kron_one_left {α : Type} [Monoid α] (u : List α) : kron [1] u = u := by simp [kron]

theorem kron_map_left {α : Type} [Semigroup α] (a : α) (b c : List α) :
    kron (b.map (a * ·)) c = (kron b c).map (a * ·) := by
  simp [kron, List.flatMap_map, List.map_flatMap, Function.comp_def, mul_assoc]

theorem kron_assoc {α : Type} [Semigroup α] (a b c : List α) :
    kron (kron a b) c = kron a (kron b c) := by
  induction a with
  | nil => simp [kron]
  | cons x a ih =>
    rw [kron_cons x a b, kron_append, kron_map_left, ih, kron_cons]

theorem foldl_kron_eq (qs : List Nat) (k : Nat) (v0 : List Int) :
    qs.foldl (fun v q => kron v (unitVec q (k % q))) v0 = kron v0 (evecR qs k) := by
  induction qs generalizing v0 with
  | nil => simp [evecR, kron_one]
  | cons q qs ih =>
    simp only [List.foldl_cons, evecR]
    rw [ih, kron_assoc]

theorem evec_eq (qs : List Nat) (step x : Nat) : evec qs step x = evecR qs (x / step) := by
  unfold evec
  rw [foldl_kron_eq, kron_one_left]

theorem pw_length (ω : ℂ) (n : Nat) : (pw ω n).length = n := by simp [pw]

theorem basisR_length (ω : Nat → ℂ) (qs : List Nat) : (basisR ω qs).length = dimOf qs := by
  induction qs with
  | nil => simp [basisR, dimOf]
  | cons q qs ih => simp [basisR, kron_length, pw_length, ih, dimOf_cons]

theorem evecR_length (qs : List Nat) (k : Nat) : (evecR qs k).length = dimOf qs := by
  induction qs with
  | nil => simp [evecR, dimOf]
  | cons q qs ih => simp [evecR, kron_length, unitVec_length, ih, dimOf_cons]

theorem dot_cons (z : Int) (u : List Int) (c : ℂ) (b : List ℂ) :
    dot (z :: u) (c :: b) = (z : ℂ) * c + dot u b := by simp [dot]

theorem dot_append (u u' : List Int) (b b' : List ℂ) (h : u.length = b.length) :
    dot (u ++ u') (b ++ b') = dot u b + dot u' b' := by
  unfold dot; rw [List.zipWith_append h]; simp

theorem dot_map_map (a : Int) (c : ℂ) (v : List Int) (e : List ℂ) :
    dot (v.map (a * ·)) (e.map (c * ·)) = (a : ℂ) * c * dot v e := by
  induction v generalizing e with
  | nil => simp [dot]
  | cons z v ih =>
    cases e with
    | nil => simp [dot]
    | cons y e =>
      simp only [List.map_cons, dot_cons]
      rw [ih]; push_cast; ring

theorem dot_map_right (c : ℂ) (v : List Int) (e : List ℂ) :
    dot v (e.map (c * ·)) = c * dot v e := by
  induction v generalizing e with
  | nil => simp [dot]
  | cons z v ih =>
    cases e with
    | nil => simp [dot]
    | cons y e =>
      simp only [List.map_cons, dot_cons]
      rw [ih]; ring

theorem dot_kron (u : List Int) (b : List ℂ) (v : List Int) (e : List ℂ)
    (hu : u.length = b.length) (hv : v.length = e.length) :
    dot (kron u v) (kron b e) = dot u b * dot v e := by
  induction u generalizing b with
  | nil =>
    have : b = [] := List.eq_nil_of_length_eq_zero hu.symm
    subst this; simp [kron, dot]
  | cons z u ih =>
    cases b with
    | nil => simp at hu
    | cons c b =>
      simp only [List.length_cons, add_left_inj] at hu
      rw [kron_cons, kron_cons, dot_append _ _ _ _ (by simp [hv]), dot_map_map, ih b hu,
        dot_cons]
      ring

theorem dot_vadd (b : List ℂ) : ∀ (u w : List Int), u.length = b.length → w.length = b.length →
    dot (vadd u w) b = dot u b + dot w b := by
  induction b with
  | nil =>
    intro u w hu hw
    have h1 : u = [] := List.eq_nil_of_length_eq_zero hu
    have h2 : w = [] := List.eq_nil_of_length_eq_zero hw
    subst h1; subst h2; simp [vadd, dot]
  | cons c b ih =>
    intro u w hu hw
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases w with
      | nil => simp at hw
      | cons z w =>
        simp only [List.length_cons, add_left_inj] at hu hw
        have : vadd (a :: u) (z :: w) = (a + z) :: vadd u w := by simp [vadd]
        rw [this, dot_cons, dot_cons, dot_cons, ih u w hu hw]
        push_cast; ring

theorem dot_zero_of_all (u : List Int) (b : List ℂ) (h : ∀ z ∈ u, z = 0) : dot u b = 0 := by
  induction u generalizing b with
  | nil => simp [dot]
  | cons z u ih =>
    cases b with
    | nil => simp [dot]
    | cons c b =>
      rw [dot_cons, h z (by simp), ih b (fun w hw => h w (by simp [hw]))]; simp

theorem dot_mem (A : Subalgebra ℤ ℂ) (b : List ℂ) (hb : ∀ c ∈ b, c ∈ A) (u : List Int) :
    dot u b ∈ A := by
  induction u generalizing b with
  | nil => simpa [dot] using A.zero_mem
  | cons z u ih =>
    cases b with
    | nil => simpa [dot] using A.zero_mem
    | cons c b =>
      rw [dot_cons]
      have hz : (z : ℂ) ∈ A := by simpa using A.algebraMap_mem z
      exact A.add_mem (A.mul_mem hz (hb c (by simp)))
        (ih b (fun c' h => hb c' (by simp [h])))

theorem basisR_mem (A : Subalgebra ℤ ℂ) (ω : Nat → ℂ) (qs : List Nat)
    (h : ∀ q ∈ qs, ω q ∈ A) : ∀ b ∈ basisR ω qs, b ∈ A := by
  induction qs with
  | nil => intro b hb; simp [basisR] at hb; subst hb; exact A.one_mem
  | cons q qs ih =>
    intro b hb
    simp only [basisR, kron, List.mem_flatMap, List.mem_map, pw, List.mem_range] at hb
    obtain ⟨x, ⟨i, hi, rfl⟩, y, hy, rfl⟩ := hb
    exact A.mul_mem (A.pow_mem (h q (by simp)) i)
      (ih (fun q' hq' => h q' (by simp [hq'])) y hy)

theorem dot_range (n : Nat) (g : Nat → Int) (h : Nat → ℂ) :
    dot ((List.range n).map g) ((List.range n).map h) = ∑ i ∈ Finset.range n, (g i : ℂ) * h i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, dot_append _ _ _ _ (by simp), ih,
      Finset.sum_range_succ]
    simp [dot]

theorem dot_unit (q c : Nat) (ω : ℂ) (hq : q.Prime) (hω : IsPrimitiveRoot ω q) (hc : c < q) :
    dot (unitVec q c) (pw ω (q - 1)) = ω ^ c := by
  have hgeom : ∑ i ∈ Finset.range q, ω ^ i = 0 := hω.geom_sum_eq_zero hq.one_lt
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  unfold unitVec pw
  simp only [Nat.add_sub_cancel, beq_iff_eq]
  rw [dot_range]
  by_cases hcn : c = n
  · subst hcn
    rw [Finset.sum_range_succ] at hgeom
    simp only [if_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul, Finset.sum_neg_distrib]
    linear_combination (-1 : ℂ) * hgeom
  · have hcn' : c < n := by omega
    simp [hcn, ite_mul, Finset.sum_ite_eq, Finset.mem_range, hcn']

theorem dot_evecR (ω : Nat → ℂ) (k : Nat) : ∀ qs : List Nat, (∀ q ∈ qs, q.Prime) →
    (∀ q ∈ qs, IsPrimitiveRoot (ω q) q) →
    dot (evecR qs k) (basisR ω qs) = (qs.map fun q => ω q ^ (k % q)).prod
  | [], _, _ => by simp [evecR, basisR, dot]
  | q :: qs, hp, hω => by
    simp only [evecR, basisR, List.map_cons, List.prod_cons]
    rw [dot_kron _ _ _ _ (by simp [unitVec_length, pw_length])
        (by rw [evecR_length, basisR_length]),
      dot_unit q _ (ω q) (hp q (by simp)) (hω q (by simp)) (Nat.mod_lt _ (hp q (by simp)).pos),
      dot_evecR ω k qs (fun q' h => hp q' (by simp [h])) (fun q' h => hω q' (by simp [h]))]

theorem dot_kron_range (R : List ℂ) (d : Nat) (hR : R.length = d) (n : Nat) :
    ∀ (f : Nat → ℂ) (u : List Int), u.length = n * d →
      dot u (kron ((List.range n).map f) R)
        = ∑ j ∈ Finset.range n, f j * dot ((u.drop (j * d)).take d) R := by
  induction n with
  | zero => intro f u hu; simp [kron, dot]
  | succ n ih =>
    intro f u hu
    rw [Nat.succ_mul] at hu
    have htake : (u.take d).length = d := by
      rw [List.length_take]; omega
    have hdrop : (u.drop d).length = n * d := by
      rw [List.length_drop]; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, kron_cons, Finset.sum_range_succ']
    conv_lhs => rw [← List.take_append_drop d u]
    rw [dot_append _ _ _ _ (by simp [htake, hR]), dot_map_right]
    have := ih (fun j => f (j + 1)) (u.drop d) hdrop
    rw [show ((List.range n).map (f ∘ Nat.succ)) = (List.range n).map (fun j => f (j + 1)) from rfl,
      this]
    have hsum : ∀ j, ((u.drop d).drop (j * d)).take d = (u.drop ((j + 1) * d)).take d := by
      intro j
      rw [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simp only [hsum, Nat.zero_mul, List.drop_zero]
    ring

theorem all_zero_of_chunks (d : Nat) (n : Nat) : ∀ u : List Int, u.length = n * d →
    (∀ j < n, ∀ z ∈ (u.drop (j * d)).take d, z = 0) → ∀ z ∈ u, z = 0 := by
  induction n with
  | zero =>
    intro u hu _ z hz
    have : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
    simp [this] at hz
  | succ n ih =>
    intro u hu h z hz
    rw [Nat.succ_mul] at hu
    rw [← List.take_append_drop d u] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h 0 (by omega) z (by simpa using hz)
    · refine ih (u.drop d) (by rw [List.length_drop]; omega)
        (fun j hj w hw => h (j + 1) (by omega) w ?_) z hz
      have hh : (u.drop d).drop (j * d) = u.drop ((j + 1) * d) := by
        rw [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hh] at hw
      exact hw

theorem not_dvd_prod (q : Nat) (hq : q.Prime) : ∀ qs : List Nat, (∀ q' ∈ qs, q'.Prime) →
    q ∉ qs → ¬ q ∣ qs.prod
  | [], _, _ => by simpa using hq.one_lt.ne'
  | a :: qs, hp, hn => by
    intro h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact hn (by simp [(Nat.prime_dvd_prime_iff_eq hq (hp a (by simp))).1 h])
    · exact not_dvd_prod q hq qs (fun q' h' => hp q' (by simp [h'])) (fun h' => hn (by simp [h'])) h

theorem faithful (ω : Nat → ℂ) : ∀ (qs : List Nat), qs.Nodup → (∀ q ∈ qs, q.Prime) →
    (∀ q ∈ qs, IsPrimitiveRoot (ω q) q) →
    ∀ (Zm : ℂ), IsPrimitiveRoot Zm qs.prod → ∀ v : List Int, v.length = dimOf qs →
      dot v (basisR ω qs) = 0 → ∀ z ∈ v, z = 0
  | [], _, _, _, Zm, _, v, hv, h0 => by
    intro z hz
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (by simpa [dimOf] using hv)
    simp at hz; subst hz
    simpa [basisR, dot] using h0
  | q :: qs, hnd, hp, hω, Zm, hZ, v, hv, h0 => by
    have hq : q.Prime := hp q (by simp)
    have hnd' : qs.Nodup := (List.nodup_cons.1 hnd).2
    have hqn : q ∉ qs := (List.nodup_cons.1 hnd).1
    have hp' : ∀ q' ∈ qs, q'.Prime := fun q' h => hp q' (by simp [h])
    have hω' : ∀ q' ∈ qs, IsPrimitiveRoot (ω q') q' := fun q' h => hω q' (by simp [h])
    have hR : (basisR ω qs).length = dimOf qs := basisR_length _ _
    rw [dimOf_cons] at hv
    have hprodpos : 0 < (q :: qs).prod := List.prod_pos (fun a ha => (hp a ha).pos)
    have hpos : 0 < qs.prod := List.prod_pos (fun a ha => (hp' a ha).pos)
    have hZ' : IsPrimitiveRoot (Zm ^ q) qs.prod := hZ.pow hprodpos (by rw [List.prod_cons])
    haveI : NeZero qs.prod := ⟨hpos.ne'⟩
    have hmem : ∀ q' ∈ qs, ω q' ∈ Algebra.adjoin ℤ ({Zm ^ q} : Set ℂ) := by
      intro q' hq'
      obtain ⟨c, hc⟩ := List.dvd_prod hq'
      have hpow : (ω q') ^ qs.prod = 1 := by
        rw [hc, pow_mul, (hω' q' hq').pow_eq_one, one_pow]
      obtain ⟨i, _, hi⟩ := hZ'.eq_pow_of_pow_eq_one hpow
      rw [← hi]
      exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) i
    set d := dimOf qs with hd
    have hdot : dot v (kron (pw (ω q) (q - 1)) (basisR ω qs))
        = ∑ j ∈ Finset.range (q - 1), ω q ^ j * dot ((v.drop (j * d)).take d) (basisR ω qs) := by
      have := dot_kron_range (basisR ω qs) d hR (q - 1) (fun j => ω q ^ j) v hv
      simpa [pw] using this
    let x : Fin q → ℂ := fun j =>
      if (j : Nat) < q - 1 then dot ((v.drop (j * d)).take d) (basisR ω qs) else 0
    have hx : ∀ j, x j ∈ Algebra.adjoin ℤ ({Zm ^ q} : Set ℂ) := by
      intro j
      simp only [x]
      split_ifs
      · exact dot_mem _ _ (basisR_mem _ _ _ hmem) _
      · exact Subalgebra.zero_mem _
    have hq1 : q - 1 + 1 = q := by have := hq.pos; omega
    have hsum : ∑ j : Fin q, ω q ^ (j : Nat) * x j = 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => ω q ^ j * (if j < q - 1 then dot ((v.drop (j * d)).take d) (basisR ω qs) else 0)) q]
      have := Finset.sum_range_succ
        (fun j => ω q ^ j * (if j < q - 1 then dot ((v.drop (j * d)).take d) (basisR ω qs) else 0))
        (q - 1)
      rw [hq1] at this
      rw [this]
      have h2 : ∑ j ∈ Finset.range (q - 1), ω q ^ j *
          (if j < q - 1 then dot ((v.drop (j * d)).take d) (basisR ω qs) else 0)
          = ∑ j ∈ Finset.range (q - 1), ω q ^ j * dot ((v.drop (j * d)).take d) (basisR ω qs) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Finset.mem_range.1 hj)]
      rw [h2, ← hdot]
      simp only [lt_irrefl, if_false, mul_zero, add_zero]
      simpa [basisR] using h0
    have hall := (cdk_prop23_vanish' q qs.prod hq (not_dvd_prod q hq qs hp' hqn) hpos (ω q)
      (Zm ^ q) (hω q (by simp)) hZ' x hx).1 hsum
    have hlast : x ⟨q - 1, by have := hq.pos; omega⟩ = 0 := by
      simp [x]
    apply all_zero_of_chunks d (q - 1) v hv
    intro j hj z hz
    have hxj : x ⟨j, by omega⟩ = 0 := by rw [hall _ ⟨q - 1, by have := hq.pos; omega⟩]; exact hlast
    simp only [x, if_pos hj] at hxj
    have hlen : ((v.drop (j * d)).take d).length = dimOf qs := by
      rw [List.length_take, List.length_drop, hv]
      have : (j + 1) * d ≤ (q - 1) * d := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at this
      omega
    exact faithful ω qs hnd' hp' hω' (Zm ^ q) hZ' _ hlen hxj z hz

/-! ## T1, second half: values, zero test, the roots `ω q` -/

theorem vadd_length (u v : List Int) : (vadd u v).length = min u.length v.length := by
  simp [vadd]

theorem msVec_aux (ω : Nat → ℂ) (qs : List Nat) (hp : ∀ q ∈ qs, q.Prime)
    (hω : ∀ q ∈ qs, IsPrimitiveRoot (ω q) q) (step : Nat) (S : List Nat) :
    ∀ acc : List Int, acc.length = dimOf qs →
      ev ω qs (S.foldl (fun acc x => vadd acc (evec qs step x)) acc)
        = ev ω qs acc + (S.map fun x => (qs.map fun q => ω q ^ ((x / step) % q)).prod).sum := by
  induction S with
  | nil => intro acc _; simp
  | cons x S ih =>
    intro acc hacc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hl : (vadd acc (evec qs step x)).length = dimOf qs := by
      rw [vadd_length, hacc, evec_length]; simp
    rw [ih _ hl]
    unfold ev
    rw [dot_vadd _ _ _ (by rw [hacc, basisR_length]) (by rw [evec_length, basisR_length]),
      evec_eq, dot_evecR ω _ qs hp hω]
    ring

theorem ev_msVec (ω : Nat → ℂ) (qs : List Nat) (hp : ∀ q ∈ qs, q.Prime)
    (hω : ∀ q ∈ qs, IsPrimitiveRoot (ω q) q) (step : Nat) (S : List Nat) :
    ev ω qs (msVec qs step S)
      = (S.map fun x => (qs.map fun q => ω q ^ ((x / step) % q)).prod).sum := by
  unfold msVec
  have hl : (List.replicate (dimOf qs) (0 : Int)).length = dimOf qs := by simp
  rw [msVec_aux ω qs hp hω step S _ hl]
  have : ev ω qs (List.replicate (dimOf qs) 0) = 0 := by
    unfold ev
    exact dot_zero_of_all _ _ (fun z hz => by simpa using (List.eq_of_mem_replicate hz))
  rw [this, zero_add]

theorem isZ_iff (v : List Int) : isZ v = true ↔ ∀ z ∈ v, z = 0 := by
  simp [isZ]

theorem ev_zero_iff (ω : Nat → ℂ) (qs : List Nat) (hnd : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime)
    (hω : ∀ q ∈ qs, IsPrimitiveRoot (ω q) q) (Zm : ℂ) (hZ : IsPrimitiveRoot Zm qs.prod)
    (v : List Int) (hv : v.length = dimOf qs) :
    isZ v = true ↔ ev ω qs v = 0 := by
  rw [isZ_iff]
  constructor
  · intro h; exact dot_zero_of_all _ _ h
  · intro h; exact faithful ω qs hnd hp hω Zm hZ v hv h

theorem sum_modEq (g : Nat → Nat) (q : Nat) : ∀ qs : List Nat, qs.Nodup → q ∈ qs →
    (∀ q' ∈ qs, q' ≠ q → q ∣ g q') → (qs.map g).sum ≡ g q [MOD q]
  | [], _, h, _ => by simp at h
  | a :: qs, hnd, hq, hg => by
    simp only [List.map_cons, List.sum_cons]
    by_cases haq : a = q
    · subst haq
      have hn : a ∉ qs := (List.nodup_cons.1 hnd).1
      have : a ∣ (qs.map g).sum := by
        apply List.dvd_sum
        intro x hx
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
        exact hg q' (by simp [hq']) (fun h => hn (h ▸ hq'))
      have h0 : (qs.map g).sum ≡ 0 [MOD a] := (Nat.modEq_zero_iff_dvd).2 this
      simpa using (Nat.ModEq.refl (g a)).add h0
    · have hqs : q ∈ qs := by simpa [Ne.symm haq] using hq
      have h1 : g a ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).2 (hg a (by simp) haq)
      have h2 := sum_modEq g q qs (List.nodup_cons.1 hnd).2 hqs
        (fun q' h' => hg q' (by simp [h']))
      simpa using h1.add h2

theorem prod_map_pow (Zm : ℂ) (g : Nat → Nat) : ∀ qs : List Nat,
    (qs.map fun q => Zm ^ g q).prod = Zm ^ (qs.map g).sum
  | [] => by simp
  | q :: qs => by simp [prod_map_pow Zm g qs, pow_add]

theorem exists_omega (qs : List Nat) (hnd : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime)
    (Zm : ℂ) (hZ : IsPrimitiveRoot Zm qs.prod) :
    ∃ ω : Nat → ℂ, (∀ q ∈ qs, IsPrimitiveRoot (ω q) q) ∧
      ∀ k : Nat, (qs.map fun q => ω q ^ (k % q)).prod = Zm ^ k := by
  have hpos : 0 < qs.prod := List.prod_pos (fun a ha => (hp a ha).pos)
  have hRc : ∀ q ∈ qs, Nat.Coprime (qs.erase q).prod q := by
    intro q hq
    have hn : q ∉ qs.erase q := hnd.not_mem_erase
    have := not_dvd_prod q (hp q hq) (qs.erase q) (fun q' h => hp q' (List.mem_of_mem_erase h)) hn
    exact ((Nat.Prime.coprime_iff_not_dvd (hp q hq)).2 this).symm
  have hex : ∀ q ∈ qs, ∃ a : Nat, (qs.erase q).prod * a % q = 1 := fun q hq =>
    (by obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hRc q hq) (hp q hq).one_lt
        exact ⟨m, hm⟩)
  choose! a ha using hex
  have hprod : ∀ q ∈ qs, qs.prod = (qs.erase q).prod * q := fun q hq => by
    rw [mul_comm]; exact (List.prod_erase hq).symm
  refine ⟨fun q => Zm ^ ((qs.erase q).prod * a q), ?_, ?_⟩
  · intro q hq
    have h1 : IsPrimitiveRoot (Zm ^ (qs.erase q).prod) q := hZ.pow hpos (hprod q hq)
    have hc : Nat.Coprime (a q) q := by
      have h := ha q hq
      have : Nat.Coprime q ((qs.erase q).prod * a q) := by
        rw [Nat.Coprime, Nat.gcd_rec, h]; simp
      exact (Nat.Coprime.coprime_mul_left_right this).symm
    show IsPrimitiveRoot (Zm ^ ((qs.erase q).prod * a q)) q
    rw [pow_mul]
    exact h1.pow_of_coprime _ hc
  · intro k
    simp only [← pow_mul]
    rw [prod_map_pow Zm (fun q => (qs.erase q).prod * a q * (k % q))]
    suffices hm : (qs.map fun q => (qs.erase q).prod * a q * (k % q)).sum ≡ k [MOD qs.prod] by
      rw [← pow_mod_orderOf Zm ((qs.map fun q => (qs.erase q).prod * a q * (k % q)).sum),
        ← pow_mod_orderOf Zm k, ← hZ.eq_orderOf]
      exact congrArg _ hm
    open Function in
    have hco : qs.Pairwise (Nat.Coprime on fun q : Nat => q) := by
      refine List.Pairwise.imp_of_mem ?_ hnd
      intro x y hx hy hne
      exact (Nat.coprime_primes (hp x hx) (hp y hy)).2 hne
    have hmap : (qs.map fun q => q) = qs := List.map_id' qs
    have key := (Nat.modEq_list_map_prod_iff (a := (qs.map fun q => (qs.erase q).prod * a q * (k % q)).sum)
      (b := k) hco)
    rw [hmap] at key
    refine key.2 ?_
    intro q hq
    refine (sum_modEq _ q qs hnd hq ?_).trans ?_
    · intro q' hq' hne
      have hdvd : q ∣ (qs.erase q').prod := by
        apply List.dvd_prod
        exact (List.mem_erase_of_ne (Ne.symm hne)).2 hq
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hdvd _) _
    · have h1 : (qs.erase q).prod * a q ≡ 1 [MOD q] := by
        have := ha q hq
        unfold Nat.ModEq
        rw [this, Nat.mod_eq_of_lt (hp q hq).one_lt]
      have := (h1.mul_right (k % q))
      simp only [one_mul] at this
      exact this.trans (Nat.mod_modEq k q)

theorem msVec_zero_iff (qs : List Nat) (hnd : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime)
    (step : Nat) (hstep : 0 < step) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (step * qs.prod))
    (S : List Nat) (hS : ∀ x ∈ S, step ∣ x) :
    isZ (msVec qs step S) = true ↔ (S.map fun x => ζ ^ x).sum = 0 := by
  have hpos : 0 < qs.prod := List.prod_pos (fun a ha => (hp a ha).pos)
  have hZ : IsPrimitiveRoot (ζ ^ step) qs.prod := hζ.pow (Nat.mul_pos hstep hpos) rfl
  obtain ⟨ω, hω, hprod⟩ := exists_omega qs hnd hp (ζ ^ step) hZ
  have hlen : (msVec qs step S).length = dimOf qs := by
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
  rw [ev_zero_iff ω qs hnd hp hω (ζ ^ step) hZ _ hlen, ev_msVec ω qs hp hω]
  have : (S.map fun x => (qs.map fun q => ω q ^ ((x / step) % q)).prod)
      = S.map fun x => ζ ^ x := by
    apply List.map_congr_left
    intro x hx
    rw [hprod, ← pow_mul, Nat.mul_div_cancel' (hS x hx)]
  rw [this]

end VanishingSums.Search
