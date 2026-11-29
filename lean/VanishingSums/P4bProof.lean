import Mathlib
import VanishingSums.Defs

/-!
# P4b `split_minimal'` (Step 3 of paper 7, Proposition 3)

Proof of the statement of `split_minimal` in `P34.lean`. General split first (`split_aux`, no
(ii) needed), then `Pᵢ ≠ 0` from (ii).
-/

namespace VanishingSums

private def ng (Q : Multiset ℂ) : Multiset ℂ := Q.map (fun x => -x)

private lemma ng_sum (Q : Multiset ℂ) : (ng Q).sum = -Q.sum := by
  unfold ng
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; ring

private lemma ng_card (Q : Multiset ℂ) : Multiset.card (ng Q) = Multiset.card Q := by
  simp [ng]

private lemma ng_ng (Q : Multiset ℂ) : ng (ng Q) = Q := by
  simp [ng, Multiset.map_map, Function.comp_def]

private lemma ng_le {R Q : Multiset ℂ} (h : R ≤ ng Q) : ng R ≤ Q := by
  have := Multiset.map_le_map (f := fun x : ℂ => -x) h
  simpa [ng, Multiset.map_map, Function.comp_def] using this

private lemma sorou_ng {Q : Multiset ℂ} (h : IsSorou Q) : IsSorou (ng Q) := by
  intro z hz
  simp only [ng, Multiset.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨n, hn, hxn⟩ := h x hx
  refine ⟨2 * n, by omega, ?_⟩
  rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hxn, one_pow]

private lemma sorou_le {P A : Multiset ℂ} (h : IsSorou A) (hle : P ≤ A) : IsSorou P :=
  fun z hz => h z (Multiset.mem_of_le hle hz)

private lemma sorou_add {P Q : Multiset ℂ} (hP : IsSorou P) (hQ : IsSorou Q) :
    IsSorou (P + Q) := by
  intro z hz
  rcases Multiset.mem_add.mp hz with h | h
  · exact hP z h
  · exact hQ z h

/-- `t ≤ P + N` splits as `P' + R` with `P' ≤ P`, `R ≤ N`. -/
private lemma split_le {t P N : Multiset ℂ} (h : t ≤ P + N) :
    ∃ P' R, P' ≤ P ∧ R ≤ N ∧ t = P' + R := by
  refine ⟨t ∩ P, t - t ∩ P, Multiset.inter_le_right, ?_, ?_⟩
  · rw [Multiset.le_iff_count] at h ⊢
    intro a
    have h1 := h a
    simp only [Multiset.count_sub, Multiset.count_inter, Multiset.count_add] at h1 ⊢
    omega
  · rw [add_tsub_cancel_of_le Multiset.inter_le_left]

private lemma split_aux : ∀ n : ℕ, ∀ A B : Multiset ℂ,
    Multiset.card A + Multiset.card B = n → IsSorou A → IsSorou B → A.sum = B.sum →
    ∃ L : List (Multiset ℂ × Multiset ℂ),
      (L.map Prod.fst).sum = A ∧ (L.map Prod.snd).sum = B ∧
      ∀ Y ∈ L, Y.1 ≤ A ∧ Y.2 ≤ B ∧ IsMinimalVanishing (Y.1 + ng Y.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hA hB hs
  by_cases h0 : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact ⟨[], by simp, by simp, by simp⟩
  -- candidate pairs
  let S : ℕ → Prop := fun k => ∃ P Q : Multiset ℂ, P ≤ A ∧ Q ≤ B ∧ P + ng Q ≠ 0 ∧
    P.sum = Q.sum ∧ Multiset.card P + Multiset.card Q = k
  have hex : ∃ k, S k := by
    refine ⟨_, A, B, le_rfl, le_rfl, ?_, hs, rfl⟩
    intro h
    apply h0
    have h1 := congrArg Multiset.card h
    simp only [Multiset.card_add, ng_card, Multiset.card_zero] at h1
    exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩
  classical
  obtain ⟨P, Q, hPA, hQB, hne, hsum, hk⟩ := Nat.find_spec hex
  have hmin : ∀ P' Q' : Multiset ℂ, P' ≤ A → Q' ≤ B → P' + ng Q' ≠ 0 → P'.sum = Q'.sum →
      Multiset.card P + Multiset.card Q ≤ Multiset.card P' + Multiset.card Q' := by
    intro P' Q' h1 h2 h3 h4
    rw [hk]
    exact Nat.find_min' hex ⟨P', Q', h1, h2, h3, h4, rfl⟩
  have hPs := sorou_le hA hPA
  have hQs := sorou_le hB hQB
  have hmv : IsMinimalVanishing (P + ng Q) := by
    refine ⟨sorou_add hPs (sorou_ng hQs), hne, ?_, ?_⟩
    · rw [Multiset.sum_add, ng_sum, hsum]; ring
    · intro t htle htne htnq htsum
      obtain ⟨P', R, hP', hR, rfl⟩ := split_le htle
      obtain ⟨R', rfl⟩ : ∃ R', R = ng R' := ⟨ng R, (ng_ng R).symm⟩
      have hQ' : R' ≤ Q := by simpa [ng_ng] using ng_le hR
      have := hmin P' R' (hP'.trans hPA) (hQ'.trans hQB) htne
        (by
          rw [Multiset.sum_add, ng_sum] at htsum
          linear_combination htsum)
      have hlt : Multiset.card (P' + ng R') < Multiset.card (P + ng Q) :=
        Multiset.card_lt_card (lt_of_le_of_ne htle htnq)
      simp only [Multiset.card_add, ng_card] at hlt
      omega
  have hpos : 0 < Multiset.card P + Multiset.card Q := by
    by_contra hc
    have h1 : Multiset.card P = 0 := by omega
    have h2 : Multiset.card Q = 0 := by omega
    apply hne
    rw [Multiset.card_eq_zero.mp h1]
    simp [ng, Multiset.card_eq_zero.mp h2]
  have hA' : IsSorou (A - P) := sorou_le hA tsub_le_self
  have hB' : IsSorou (B - Q) := sorou_le hB tsub_le_self
  have hs' : (A - P).sum = (B - Q).sum := by
    have e1 := congrArg Multiset.sum (add_tsub_cancel_of_le hPA)
    have e2 := congrArg Multiset.sum (add_tsub_cancel_of_le hQB)
    rw [Multiset.sum_add] at e1 e2
    linear_combination e1 - e2 + hs - hsum
  obtain ⟨L, hL1, hL2, hL3⟩ := ih
    (Multiset.card (A - P) + Multiset.card (B - Q))
    (by
      have c1 := Multiset.card_le_card hPA
      have c2 := Multiset.card_le_card hQB
      have e1 := Multiset.card_sub hPA
      have e2 := Multiset.card_sub hQB
      omega) (A - P) (B - Q) rfl hA' hB' hs'
  refine ⟨(P, Q) :: L, ?_, ?_, ?_⟩
  · simp [hL1, add_tsub_cancel_of_le hPA]
  · simp [hL2, add_tsub_cancel_of_le hQB]
  · intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY
    · exact ⟨hPA, hQB, hmv⟩
    · obtain ⟨a, b, c⟩ := hL3 Y hY
      exact ⟨a.trans tsub_le_self, b.trans tsub_le_self, c⟩

theorem split_minimal' (f₀ g : Multiset ℂ) (hf₀ : IsSorou f₀) (hg : IsSorou g)
    (hval : g.sum = f₀.sum) (hnz : g.sum ≠ 0)
    (hii : ∀ t ≤ g, t ≠ 0 → t ≠ g → t.sum ≠ 0) :
    ∃ L : List (Multiset ℂ × Multiset ℂ),
      (L.map Prod.fst).sum = f₀ ∧ (L.map Prod.snd).sum = g ∧
      ∀ Y ∈ L, Y.1 ≠ 0 ∧ IsMinimalVanishing (Y.1 + Y.2.map (fun x => -x)) := by
  obtain ⟨L, h1, h2, h3⟩ := split_aux _ f₀ g rfl hf₀ hg hval.symm
  refine ⟨L, h1, h2, fun Y hY => ?_⟩
  obtain ⟨a, b, c⟩ := h3 Y hY
  refine ⟨?_, c⟩
  intro h0
  obtain ⟨_, hne, hv, _⟩ := c
  rw [h0, zero_add] at hv hne
  rw [ng_sum] at hv
  have hQ0 : Y.2.sum = 0 := by linear_combination -hv
  by_cases hQg : Y.2 = g
  · exact hnz (hQg ▸ hQ0)
  · refine hii Y.2 b ?_ hQg hQ0
    intro hz
    apply hne
    simp [ng, hz]

end VanishingSums

#print axioms VanishingSums.split_minimal'
