import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T3
import VanishingSums.P34
import VanishingSums.T7a

/-!
# M3, item T7b: list helpers and the normal form in exponents
(`research/vanishing-sums/t7-strategy.md`, Section 2.2 and Section 5.5, brief 2)

* `shiftL_congr`, `msDiff_complete`, `forall₂_perm`: list helpers;
* `nf_exps`: the normal form (P4a) with P3b applied, read as exponent lists `F j = ex ζ N17 (f j)`.

`msortD_mem` and `msortD_cover` are not part of this file (Section 5.5 moves them to T9b).
-/

namespace VanishingSums.Search

theorem shiftL_congr (N : ℕ) {t u : ℕ} (h : t % N = u % N) (S : List ℕ) :
    shiftL N t S = shiftL N u S := by
  unfold shiftL
  apply List.map_congr_left
  intro s _
  rw [Nat.add_mod, h, ← Nat.add_mod]

theorem msDiff_complete : ∀ (Y P r : List ℕ), Y.Pairwise (· ≤ ·) → P.Pairwise (· ≤ ·) →
    (P ++ r).Perm Y → ∃ rest, msDiff Y P = some rest ∧ rest.Perm r := by
  intro Y
  induction Y with
  | nil =>
    intro P r _ _ h
    have h0 := h.length_eq
    simp at h0
    obtain ⟨rfl, rfl⟩ := h0
    exact ⟨[], by simp [msDiff], List.Perm.refl _⟩
  | cons y ys ih =>
    intro P r hY hP h
    rcases P with _ | ⟨p, ps⟩
    · exact ⟨y :: ys, by simp [msDiff], by simpa using h.symm⟩
    · have hyys := (List.pairwise_cons.1 hY)
      have hpps := (List.pairwise_cons.1 hP)
      have hpY : p ∈ y :: ys := h.subset (by simp)
      have hyp : y ≤ p := by
        rcases List.mem_cons.1 hpY with rfl | hm
        · exact le_rfl
        · exact hyys.1 p hm
      rcases hyp.eq_or_lt with heq | hlt
      · subst heq
        have h' : (ps ++ r).Perm ys := by
          have := h
          simpa using this
        obtain ⟨rest, hr, hrp⟩ := ih ps r hyys.2 hpps.2 h'
        exact ⟨rest, by simp [msDiff, hr], hrp⟩
      · have hyr : y ∈ r := by
          have hy : y ∈ (p :: ps) ++ r := h.symm.subset (by simp)
          rcases List.mem_append.1 hy with hm | hm
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (hpps.1 y hm) (by omega)
          · exact hm
        have hre : r.Perm (y :: r.erase y) := List.perm_cons_erase hyr
        have h2 : ((p :: ps) ++ r.erase y).Perm ys := by
          have h3 : ((p :: ps) ++ y :: r.erase y).Perm (y :: ys) :=
            ((List.Perm.append_left _ hre.symm)).trans h
          exact (List.perm_cons y).1 ((List.perm_middle).symm.trans h3)
        obtain ⟨rest, hr, hrp⟩ := ih (p :: ps) (r.erase y) hyys.2 hP h2
        refine ⟨y :: rest, ?_, (List.Perm.cons y hrp).trans hre.symm⟩
        have hne : ¬ (y == p) = true := by simp; omega
        simp [msDiff, hne, hlt, hr]

theorem forall₂_perm {α β : Type} {R : α → β → Prop} {as : List α} {bs bs' : List β}
    (h : List.Forall₂ R as bs) (hp : bs'.Perm bs) :
    ∃ as', as'.Perm as ∧ List.Forall₂ R as' bs' := by
  induction hp generalizing as with
  | nil =>
    cases h
    exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
  | cons x _ ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨as0, hp0, h0⟩ := ih hrest
      exact ⟨_ :: as0, List.Perm.cons _ hp0, List.Forall₂.cons hab h0⟩
  | swap x y l =>
    cases h with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hrest2 =>
        exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, List.Forall₂.cons h2 (List.Forall₂.cons h1 hrest2)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨a2, hp2, h2⟩ := ih2 h
    obtain ⟨a1, hp1, h1⟩ := ih1 h2
    exact ⟨a1, hp1.trans hp2, h1⟩

end VanishingSums.Search

namespace VanishingSums

open Search

theorem not_dvd_primorial {p : ℕ} (hp : p ∈ PR17) (h3 : 3 ≤ p) : ¬ p ∣ primorial (p - 1) := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide +kernel

theorem primorial_pos' {p : ℕ} : 0 < primorial (p - 1) := by
  unfold primorial
  exact Finset.prod_pos (fun i hi => (Finset.mem_filter.1 hi).2.pos)

theorem primorial_dvd_N17 {p : ℕ} (hp : p ∈ PR17) (h3 : 3 ≤ p) : primorial (p - 1) ∣ N17 := by
  rcases mem_PR17_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | decide +kernel

theorem nf_exps (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (s : Multiset ℂ) (hs : IsMinimalVanishing s)
    (hw3 : 3 ≤ Multiset.card s) (hw : Multiset.card s ≤ 17) :
    ∃ p : ℕ, ∃ hp3 : 3 ≤ p, p ∈ PR17 ∧ p ≤ Multiset.card s ∧ ∃ F : Fin p → List ℕ,
      (∀ j, ∀ x ∈ F j, x < N17 ∧ N17 / mpOf PR17 p ∣ x) ∧
      0 ∈ F ⟨0, by omega⟩ ∧ (∀ k, (F ⟨0, by omega⟩).length ≤ (F k).length) ∧
      (∑ j : Fin p, (F j).length) = Multiset.card s ∧
      RotEquiv (cdkSum p (ζ ^ (N17 / p)) (fun j => ofExps ζ (F j))) s ∧
      (∀ j, (ofExps ζ (F j)).sum = (ofExps ζ (F ⟨0, by omega⟩)).sum) ∧
      (ofExps ζ (F ⟨0, by omega⟩)).sum ≠ 0 ∧
      (∀ j, ∀ t : List ℕ, List.Subperm t (F j) → 0 < t.length → t.length < (F j).length →
        (ofExps ζ t).sum ≠ 0) ∧
      ¬ ∃ z : ℂ, ∀ j, ∃ t : List ℕ, List.Subperm t (F j) ∧ 0 < t.length ∧ t.length < (F j).length ∧
        (ofExps ζ t).sum = z := by
  have hN0 : 0 < N17 := by unfold N17; norm_num
  obtain ⟨p, hpP, hpc, hnf⟩ := normal_form s hs
  have hpR : p ∈ PR17 := prime_mem_PR17 hpP (by omega)
  have hp1 : 1 ≤ p := hpP.one_lt.le
  have hζp : IsPrimitiveRoot (ζ ^ (N17 / p)) p := hζ.pow hN0 (by
    exact N17_eq_shift hpR)
  obtain ⟨f, hf, hf0, hrot⟩ := hnf _ hζp
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have hp2 : p = 2 := by have := hpP.two_le; omega
    subst hp2
    have hneg : ζ ^ (N17 / 2) = -1 := hζp.eq_neg_one_of_two_right
    rw [hneg] at hrot
    exact normal_form_p_ne_two hs hw3 f (fun j z hz => hf j z hz) hrot
  have hm := primorial_dvd_N17 hpR hp3
  have hmpos := primorial_pos' (p := p)
  have hN : N17 = N17 / primorial (p - 1) * primorial (p - 1) := (Nat.div_mul_cancel hm).symm
  have hmp : mpOf PR17 p = primorial (p - 1) := mpOf_eq hpR hp3
  have hroot : ∀ j, ∀ z ∈ f j, z ^ N17 = 1 := by
    intro j z hz
    obtain ⟨c, hc⟩ := hm
    rw [hc, pow_mul, hf j z hz, one_pow]
  have hfF : ∀ j, ofExps ζ (ex ζ N17 (f j)) = f j := fun j => ofExps_ex hζ hN0 (hroot j)
  have h0pos : 0 < p := by omega
  refine ⟨p, hp3, hpR, hpc, fun j => ex ζ N17 (f j), ?_⟩
  have hlen : ∀ j, (ex ζ N17 (f j)).length = Multiset.card (f j) := by
    intro j; unfold ex; simp
  have hrot' : RotEquiv (cdkSum p (ζ ^ (N17 / p)) f) s := rotEquiv_symm hrot
  have hcard : Multiset.card (cdkSum p (ζ ^ (N17 / p)) f) = Multiset.card s :=
    card_of_rotEquiv hrot
  rw [p3_card_cdkSum] at hcard
  have hmin := minimal_of_rotEquiv hs hrot
  obtain ⟨h1f0, hleast⟩ := hf0 ⟨0, h0pos⟩ rfl
  have hne : ∀ j, f j ≠ 0 := by
    intro j hj
    have := hleast j
    have h1 : 0 < Multiset.card (f ⟨0, h0pos⟩) := Multiset.card_pos_iff_exists_mem.2 ⟨1, h1f0⟩
    have h2 : Multiset.card (f j) = 0 := by rw [hj]; simp
    omega
  obtain ⟨hval, hnz, hii, hiii⟩ := criteria_of_minimal p (primorial (p - 1)) hpP
    (not_dvd_primorial hpR hp3) hmpos (ζ ^ (N17 / p)) hζp f hf hne hmin
  have hsub : ∀ j, ∀ t : List ℕ, List.Subperm t (ex ζ N17 (f j)) → 0 < t.length →
      t.length < (ex ζ N17 (f j)).length →
      ofExps ζ t ≤ f j ∧ ofExps ζ t ≠ 0 ∧ ofExps ζ t ≠ f j := by
    intro j t ht h0 h1
    have hle : ofExps ζ t ≤ f j := by
      rw [← hfF j]
      unfold ofExps
      exact Multiset.map_le_map (Multiset.coe_le.2 ht) |> fun h => by simpa using h
    have hc : Multiset.card (ofExps ζ t) = t.length := by simp [ofExps]
    refine ⟨hle, ?_, ?_⟩
    · intro h; rw [h] at hc; simp at hc; omega
    · intro h; rw [h, ← hlen j] at hc; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x hx
    unfold ex at hx
    rw [Multiset.mem_toList, Multiset.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨lg_lt hN0 z, ?_⟩
    rw [hmp]
    exact dvd_lg hζ hN hmpos (by rw [← hmp] at hf; simpa [hmp] using hf j z hz)
  · have : (0 : ℕ) = lg ζ N17 1 := by
      have := lg_pow hζ (x := 0) hN0
      simpa using this.symm
    unfold ex
    rw [Multiset.mem_toList, Multiset.mem_map]
    exact ⟨1, h1f0, this.symm⟩
  · intro k; rw [hlen, hlen]; exact hleast k
  · simpa [hlen] using hcard
  · simpa [hfF] using hrot'
  · intro j; rw [hfF, hfF]; exact hval _ _
  · rw [hfF]; exact hnz _
  · intro j t ht h0 h1 hz
    obtain ⟨hle, hn0, hnf'⟩ := hsub j t ht h0 h1
    have := hii j _ hle hn0 hnf'
    exact this hz
  · rintro ⟨z, hz⟩
    apply hiii
    refine ⟨z, fun j => ?_⟩
    obtain ⟨t, ht, h0, h1, hs'⟩ := hz j
    obtain ⟨hle, hn0, hnf'⟩ := hsub j t ht h0 h1
    exact ⟨_, hle, hn0, hnf', hs'⟩

#print axioms Search.shiftL_congr
#print axioms Search.msDiff_complete
#print axioms Search.forall₂_perm
#print axioms nf_exps

end VanishingSums
