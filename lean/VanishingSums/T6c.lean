import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T6

/-!
# M4, item T6c: raw-candidate chunks tile the full raw list

If the chunk units of a group tile as `cTile` demands (which `planOK` checks), the union of
`rawChunk` over the units is the full raw candidate list `rawChunk … 0 BIG 0 BIG` (equal to the
unsliced list when `setParts f0` and `cls` have at most `BIG` entries). Hence `candCompl` on every
unit puts every accepted raw candidate into `C`.
-/

namespace VanishingSums.Search

/-- The per-block candidate lists of `rawChunk`, first block over `cl0`, others over `cls`. -/
def Eb (N half Nm bmax : Nat) (cls cl0 : List (List Nat)) (blocks : List (List Nat)) :
    List (List (List Nat)) :=
  blocks.mapIdx fun i P => ecand N half Nm (if i == 0 then cl0 else cls) P bmax

theorem rawChunk_mem (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat)) (a : Nat)
    (f0 : List Nat) (b0 b1 c0 c1 : Nat) (g : List Nat) :
    g ∈ rawChunk N PR w p cls a f0 b0 b1 c0 c1 ↔
      ∃ blocks ∈ ((setParts f0).drop b0).take (b1 - b0),
        g ∈ prodCands (bmaxOf w p a)
          (Eb N (N / 2) (NmOf N PR p) (bmaxOf w p a) cls ((cls.drop c0).take (c1 - c0)) blocks) := by
  simp only [rawChunk, List.mem_flatMap, Eb]

theorem ecand_mem (N half Nm : Nat) (cl : List (List Nat)) (P : List Nat) (bmax : Nat)
    (g : List Nat) :
    g ∈ ecand N half Nm cl P bmax ↔ ∃ S ∈ cl, g ∈ ecand N half Nm [S] P bmax := by
  simp only [ecand, List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro ⟨S, hS, h⟩; exact ⟨S, hS, S, rfl, h⟩
  · rintro ⟨S, hS, S', rfl, h⟩; exact ⟨S', hS, h⟩

theorem prodCands_cons_mem (bmax : Nat) (E : List (List Nat)) (R : List (List (List Nat)))
    (m : List Nat) :
    m ∈ prodCands bmax (E :: R) ↔
      ∃ acc ∈ prodCands bmax R, ∃ g ∈ E, acc.length + g.length ≤ bmax ∧ g ++ acc = m := by
  simp only [prodCands, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨acc, h, g, ⟨hg, hl⟩, rfl⟩; exact ⟨acc, h, g, hg, hl, rfl⟩
  · rintro ⟨acc, h, g, hg, hl, rfl⟩; exact ⟨acc, h, g, ⟨hg, hl⟩, rfl⟩

theorem Eb_cons (N half Nm bmax : Nat) (cls : List (List Nat)) (P0 : List Nat)
    (rest : List (List Nat)) :
    ∃ R, ∀ cl0, Eb N half Nm bmax cls cl0 (P0 :: rest) = ecand N half Nm cl0 P0 bmax :: R :=
  ⟨rest.mapIdx fun i P => ecand N half Nm cls P bmax, fun cl0 => by
    simp [Eb, List.mapIdx_cons]⟩

/-- Monotone in the first-block list, and union over its elements. -/
theorem prodCands_Eb_iff (N half Nm bmax : Nat) (cls : List (List Nat)) (blocks : List (List Nat))
    (hb : blocks ≠ []) (cl0 : List (List Nat)) (g : List Nat) :
    g ∈ prodCands bmax (Eb N half Nm bmax cls cl0 blocks) ↔
      ∃ S ∈ cl0, g ∈ prodCands bmax (Eb N half Nm bmax cls [S] blocks) := by
  cases blocks with
  | nil => exact absurd rfl hb
  | cons P0 rest =>
    obtain ⟨R, hR⟩ := Eb_cons N half Nm bmax cls P0 rest
    simp only [hR, prodCands_cons_mem]
    constructor
    · rintro ⟨acc, hacc, g0, hg0, hl, rfl⟩
      obtain ⟨S, hS, hg0'⟩ := (ecand_mem _ _ _ _ _ _ _).1 hg0
      exact ⟨S, hS, acc, hacc, g0, hg0', hl, rfl⟩
    · rintro ⟨S, hS, acc, hacc, g0, hg0, hl, rfl⟩
      exact ⟨acc, hacc, g0, (ecand_mem _ _ _ _ _ _ _).2 ⟨S, hS, hg0⟩, hl, rfl⟩

theorem prodCands_Eb_mono (N half Nm bmax : Nat) (cls : List (List Nat)) (blocks : List (List Nat))
    (cl0 cl0' : List (List Nat)) (hs : ∀ S ∈ cl0, S ∈ cl0') (g : List Nat)
    (h : g ∈ prodCands bmax (Eb N half Nm bmax cls cl0 blocks)) :
    g ∈ prodCands bmax (Eb N half Nm bmax cls cl0' blocks) := by
  cases blocks with
  | nil => exact h
  | cons P0 rest =>
    obtain ⟨S, hS, h'⟩ := (prodCands_Eb_iff N half Nm bmax cls (P0 :: rest) (by simp) cl0 g).1 h
    exact (prodCands_Eb_iff N half Nm bmax cls (P0 :: rest) (by simp) cl0' g).2 ⟨S, hs S hS, h'⟩

theorem blocks_nil_indep (N half Nm bmax : Nat) (cls cl0 cl0' : List (List Nat)) :
    Eb N half Nm bmax cls cl0 [] = Eb N half Nm bmax cls cl0' [] := rfl

/-- Slice membership by index. -/
theorem mem_slice {α : Type} (L : List α) (b0 b1 : Nat) (x : α) :
    x ∈ (L.drop b0).take (b1 - b0) ↔ ∃ i, b0 ≤ i ∧ i < b1 ∧ ∃ h : i < L.length, L[i] = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_drop] at hk
    refine ⟨b0 + k, by omega, by omega, by omega, ?_⟩
    simp
  · rintro ⟨i, h0, h1, hi, rfl⟩
    refine List.mem_iff_getElem.2 ⟨i - b0, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega

/-- State `(b, c)`: positions `> b`, and position `b` with first-block index `≥ c`, are covered. -/
theorem cTile_cover : ∀ (K : List (Nat × Nat × Nat × Nat)) (b c : Nat), cTile b c K = true →
    ∀ i j, i < BIG → j < BIG → (b < i ∨ (b = i ∧ c ≤ j)) →
      ∃ u ∈ K, u.1 ≤ i ∧ i < u.2.1 ∧ u.2.2.1 ≤ j ∧ j < u.2.2.2
  | [], b, c, h, i, j, hi, hj, hc => by
    simp only [cTile, Bool.and_eq_true, beq_iff_eq] at h
    omega
  | (b0, b1, c0, c1) :: r, b, c, h, i, j, hi, hj, hc => by
    simp only [cTile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hb0, hc0⟩, hbb1⟩, hcc1⟩, hc1B⟩, hrest⟩ := h
    subst hb0; subst hc0
    by_cases hfull : c0 = 0 ∧ c1 = BIG
    · rw [if_pos hfull] at hrest
      obtain ⟨h0, h1⟩ := hfull
      by_cases hib : i < b1
      · exact ⟨_, List.mem_cons_self .., by simp only; omega⟩
      · obtain ⟨u, hu, hu'⟩ := cTile_cover r b1 0 hrest i j hi hj (by omega)
        exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩
    · rw [if_neg hfull] at hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨hb1, hrest⟩ := hrest
      by_cases hc1 : c1 = BIG
      · rw [if_pos hc1] at hrest
        by_cases hib : i < b1
        · exact ⟨_, List.mem_cons_self .., by simp only; omega⟩
        · obtain ⟨u, hu, hu'⟩ := cTile_cover r b1 0 hrest i j hi hj (by omega)
          exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩
      · rw [if_neg hc1] at hrest
        by_cases hib : i = b0 ∧ j < c1
        · exact ⟨_, List.mem_cons_self .., by simp only; omega⟩
        · obtain ⟨u, hu, hu'⟩ := cTile_cover r b0 c1 hrest i j hi hj (by omega)
          exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩

theorem start_ok (i j : Nat) : 0 < i ∨ (0 = i ∧ 0 ≤ j) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact Or.inr ⟨h.symm, Nat.zero_le _⟩
  · exact Or.inl h

/-- **T6c.** Units that tile (`cTile 0 0`) cover exactly the full raw list. -/
theorem rawChunk_tile (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat)) (a : Nat)
    (f0 : List Nat) (hP : (setParts f0).length ≤ BIG) (hc : cls.length ≤ BIG)
    (K : List (Nat × Nat × Nat × Nat)) (hK : cTile 0 0 K = true) (g : List Nat) :
    g ∈ rawChunk N PR w p cls a f0 0 BIG 0 BIG ↔
      ∃ u ∈ K, g ∈ rawChunk N PR w p cls a f0 u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  simp only [rawChunk_mem]
  constructor
  · rintro ⟨blocks, hbl, hg⟩
    obtain ⟨i, -, -, hi, rfl⟩ := (mem_slice _ _ _ _).1 hbl
    have hiB : i < BIG := lt_of_lt_of_le hi hP
    have hB0 : 0 < BIG := by decide
    by_cases hnil : (setParts f0)[i] = []
    · obtain ⟨⟨b0, b1, c0, c1⟩, hu, h1, h2, h3, h4⟩ :=
        cTile_cover K 0 0 hK i 0 hiB hB0 (start_ok i 0)
      simp only at h1 h2 h3 h4
      refine ⟨_, hu, _, (mem_slice _ _ _ _).2 ⟨i, h1, h2, hi, rfl⟩, ?_⟩
      rw [hnil] at hg ⊢
      exact hg
    · obtain ⟨S, hS, hg'⟩ := (prodCands_Eb_iff _ _ _ _ _ _ hnil _ g).1 hg
      obtain ⟨j, -, -, hj, rfl⟩ := (mem_slice _ _ _ _).1 hS
      have hjB : j < BIG := lt_of_lt_of_le hj hc
      obtain ⟨⟨b0, b1, c0, c1⟩, hu, h1, h2, h3, h4⟩ :=
        cTile_cover K 0 0 hK i j hiB hjB (start_ok i j)
      simp only at h1 h2 h3 h4
      refine ⟨_, hu, _, (mem_slice _ _ _ _).2 ⟨i, h1, h2, hi, rfl⟩, ?_⟩
      refine prodCands_Eb_mono _ _ _ _ _ _ [cls[j]] _ ?_ g hg'
      intro S' hS'
      rw [List.mem_singleton] at hS'
      subst hS'
      exact (mem_slice _ _ _ _).2 ⟨j, h3, h4, hj, rfl⟩
  · rintro ⟨u, hu, blocks, hbl, hg⟩
    obtain ⟨i, -, -, hi, rfl⟩ := (mem_slice _ _ _ _).1 hbl
    refine ⟨_, (mem_slice _ _ _ _).2 ⟨i, Nat.zero_le _, lt_of_lt_of_le hi hP, hi, rfl⟩, ?_⟩
    refine prodCands_Eb_mono _ _ _ _ _ _ _ _ ?_ g hg
    intro S hS
    obtain ⟨j, -, -, hj, rfl⟩ := (mem_slice _ _ _ _).1 hS
    exact (mem_slice _ _ _ _).2 ⟨j, Nat.zero_le _, lt_of_lt_of_le hj hc, hj, rfl⟩

/-- Every accepted raw candidate is in `C`, given `candCompl` on every unit of a tiling. -/
theorem rawChunk_accepted (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat)) (a : Nat)
    (f0 : List Nat) (C : List (List Nat)) (hP : (setParts f0).length ≤ BIG)
    (hc : cls.length ≤ BIG) (K : List (Nat × Nat × Nat × Nat)) (hK : cTile 0 0 K = true)
    (hU : ∀ u ∈ K, candCompl N PR w p cls a f0 C u.1 u.2.1 u.2.2.1 u.2.2.2 = true)
    (g : List Nat) (hg : g ∈ rawChunk N PR w p cls a f0 0 BIG 0 BIG)
    (hok : candOk N PR p a f0 g = true) : pack g ∈ C.map pack := by
  obtain ⟨u, hu, hgu⟩ := (rawChunk_tile N PR w p cls a f0 hP hc K hK g).1 hg
  have := hU u hu
  simp only [candCompl, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this g hgu with h | h
  · simpa using h
  · rw [hok] at h; exact absurd h (by simp)

/-- The same in the form `weight_step` uses: the `CJob`s `ks` of one group (same `p, a, f0, C`,
classes `clsAt Lp p`) tile. -/
theorem rawChunk_accepted_jobs (N : Nat) (PR : List Nat) (w : Nat)
    (Lp : List (Nat × List (List Nat))) (p a : Nat) (f0 : List Nat) (C : List (List Nat))
    (hP : (setParts f0).length ≤ BIG) (hc : (clsAt Lp p).length ≤ BIG) (ks : List CJob)
    (hk : ∀ j ∈ ks, j.p = p ∧ j.a = a ∧ j.f0 = f0 ∧ j.C = C)
    (hK : cTile 0 0 (ks.map fun j => (j.b0, j.b1, j.c0, j.c1)) = true)
    (hU : ∀ j ∈ ks, cjobOK N PR w Lp j = true) (g : List Nat)
    (hg : g ∈ rawChunk N PR w p (clsAt Lp p) a f0 0 BIG 0 BIG)
    (hok : candOk N PR p a f0 g = true) : pack g ∈ C.map pack := by
  refine rawChunk_accepted N PR w p (clsAt Lp p) a f0 C hP hc _ hK ?_ g hg hok
  intro u hu
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
  obtain ⟨h1, h2, h3, h4⟩ := hk j hj
  have := hU j hj
  simp only [cjobOK] at this
  rw [h1, h2, h3, h4] at this
  exact this

#print axioms rawChunk_tile
#print axioms rawChunk_accepted
#print axioms rawChunk_accepted_jobs

end VanishingSums.Search
