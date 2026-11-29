import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T3
import VanishingSums.T9a
import VanishingSums.T9b
import VanishingSums.T9c

/-!
# T10, generic part: from a weight's certificate to its packed class list

For any weight `w` and key list `Cw` (the `Cw` constant of a `VSCert.W<w>` module), the packed list
`C = Cw.map (cOfKey w)` (data convention `c = pack l.reverse`, `unpack w c = l`) gives the classes
`C.map (unpack w)` (sorted canonical exponent lists). From `cert_w`, the canonicity facts of the
`Canon` pieces and `strictSorted C` this file proves soundness, completeness and distinctness of
`C.map (unpack w)`. No data appears here, so it is checked against weight 15 before weight 17.
-/

namespace VSCert

open VanishingSums VanishingSums.Search

theorem ofExps_reverse (ζ : ℂ) (l : List ℕ) : ofExps ζ l.reverse = ofExps ζ l := by
  unfold ofExps
  exact Multiset.coe_eq_coe.2 ((List.reverse_perm l).map _)

theorem length_unpack (w c : ℕ) : (unpack w c).length = w := by simp [unpack]

theorem unpack_cOfKey (w k : ℕ) (h : ∀ x ∈ unpack w k, x < 2 ^ 19) :
    unpack w (cOfKey w k) = (unpack w k).reverse := by
  have := unpack_pack (unpack w k) h
  rw [length_unpack] at this
  exact this

theorem N17_lt : N17 < 2 ^ 19 := by norm_num [N17]

/-- Index form of the canon pieces: `canonAt N w Cw i` is the statement of `canon_m_t`. -/
def canonAt (N w : ℕ) (Cw : List ℕ) (i : ℕ) : Bool := canonPk N w (cOfKey w (Cw.getD i 0))

theorem canon_of_idx (N w : ℕ) (Cw : List ℕ)
    (h : (List.range Cw.length).all (canonAt N w Cw) = true) :
    ∀ k ∈ Cw, canonPk N w (cOfKey w k) = true := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  have e : Cw.getD i 0 = Cw[i] := by simp [List.getD_eq_getElem?_getD, hi]
  unfold canonAt at this
  rw [e] at this
  exact this

theorem classes_sound (ζ : ℂ) (w : ℕ) (Cw : List ℕ)
    (hs : SoundL ζ (Cw.map (unpack w)) w)
    (hb : ∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) :
    SoundL ζ ((Cw.map (cOfKey w)).map (unpack w)) w := by
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
  have hkb : ∀ x ∈ unpack w k, x < 2 ^ 19 := fun x hx =>
    lt_trans (hb _ (List.mem_map_of_mem hk) x hx) N17_lt
  rw [unpack_cOfKey w k hkb, ofExps_reverse, List.length_reverse]
  exact hs _ (List.mem_map_of_mem hk)

theorem classes_complete (ζ : ℂ) (w : ℕ) (Cw : List ℕ)
    (hc : CompleteW ζ (Cw.map (unpack w)) w)
    (hb : ∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) :
    CompleteW ζ ((Cw.map (cOfKey w)).map (unpack w)) w := by
  intro s hs hw
  obtain ⟨l, hl, h⟩ := hc s hs hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
  have hkb : ∀ x ∈ unpack w k, x < 2 ^ 19 := fun x hx =>
    lt_trans (hb _ (List.mem_map_of_mem hk) x hx) N17_lt
  refine ⟨unpack w (cOfKey w k), List.mem_map_of_mem (List.mem_map_of_mem hk), ?_⟩
  rw [unpack_cOfKey w k hkb, ofExps_reverse]
  exact h

theorem classes_bound (w : ℕ) (Cw : List ℕ)
    (hb : ∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) :
    ∀ l ∈ (Cw.map (cOfKey w)).map (unpack w), ∀ x ∈ l, x < N17 := by
  intro l hl x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
  have hkb : ∀ x ∈ unpack w k, x < 2 ^ 19 := fun x hx =>
    lt_trans (hb _ (List.mem_map_of_mem hk) x hx) N17_lt
  rw [unpack_cOfKey w k hkb, List.mem_reverse] at hx
  exact hb _ (List.mem_map_of_mem hk) x hx

/-- Distinctness: canonical packed classes in strictly increasing order are pairwise not rotation
equivalent. Stated for the packed list `C` directly (the data constant). -/
theorem classes_distinct (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ) (C : List ℕ)
    (hcan : ∀ c ∈ C, canonPk N17 w c = true) (hnd : C.Nodup)
    (hb : ∀ l ∈ C.map (unpack w), ∀ x ∈ l, x < N17) :
    (C.map (unpack w)).Pairwise (fun l l' => ¬ RotEquiv (ofExps ζ l) (ofExps ζ l')) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ hnd
  intro c c' hc hc' hne hrot
  have b1 := hb _ (List.mem_map_of_mem hc)
  have b2 := hb _ (List.mem_map_of_mem hc')
  have h1 := hcan c hc
  have h2 := hcan c' hc'
  simp only [canonPk, Bool.and_eq_true, beq_iff_eq] at h1 h2
  have hk := (canonKey_eq_iff_rotEquiv (by norm_num [N17]) (by norm_num [N17]) hζ b1 b2).2 hrot
  rw [h1.2, h2.2] at hk
  have hl : unpack w c = unpack w c' := (Prod.mk.inj hk).2
  have : c = c' := by rw [← h1.1, ← h2.1, hl]
  exact hne this

/-- The keys are fixed by `cOfKey ∘ cOfKey` (kernel-checkable), so `cOfKey` is injective on them,
and a strictly sorted key list gives a `Nodup` packed list. -/
theorem nodup_cOfKey (w : ℕ) (Cw : List ℕ) (hs : strictSorted Cw = true)
    (hf : Cw.all (fun k => cOfKey w (cOfKey w k) == k) = true) : (Cw.map (cOfKey w)).Nodup := by
  refine (strictSorted_nodup hs).map_on ?_
  intro a ha b hb e
  have h1 := beq_iff_eq.1 (List.all_eq_true.1 hf a ha)
  have h2 := beq_iff_eq.1 (List.all_eq_true.1 hf b hb)
  rw [← h1, ← h2, e]

end VSCert
