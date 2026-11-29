import VanishingSums.Search
import VanishingSums.Defs

/-!
# M3, lemma T3 (`research/vanishing-sums/m3-design.md`, Section 3)

`canonKey N S` is a canonical form of `S` up to rotation mod `N`.

Hypotheses added to the design text (all needed, all met at `N17 = 510510`):
* `0 < N` and every element of the list is `< N` (a shift is taken mod `N`);
* `N ≤ 2^19 = 524288` for the invariance statements: `pack` is injective only on lists with
  entries below `2^19`, and a tie between two candidate keys would otherwise depend on the order
  of the candidates;
* `0 < N` for the root of unity statement (`IsPrimitiveRoot ζ 0` is a non torsion element).

Results:
* `canonKey_snd_shift`: `(canonKey N S).2 = isort (shiftL N t S)` for some `t`.
* `canonKey_shiftL`: `canonKey N (shiftL N t S) = canonKey N S`.
* `rotEquiv_iff_perm_shift`: `RotEquiv (ofExps ζ l) (ofExps ζ l') ↔ ∃ t, l' ~ shiftL N t l`.
* `canonKey_eq_iff_rotEquiv`: `canonKey N l = canonKey N l' ↔ RotEquiv (ofExps ζ l) (ofExps ζ l')`.
-/

namespace VanishingSums.Search

/-- Shift every exponent by `t` modulo `N`. -/
def shiftL (N t : ℕ) (l : List ℕ) : List ℕ := l.map fun s => (s + t) % N

/-! ## Sorting -/

theorem ins_eq (x : ℕ) (l : List ℕ) : ins x l = List.orderedInsert (· ≤ ·) x l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [ins, List.orderedInsert, ih]

theorem isort_eq (l : List ℕ) : isort l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ins a (isort l) = _
    rw [ih, ins_eq]; rfl

theorem isort_perm (l : List ℕ) : (isort l).Perm l := by
  rw [isort_eq]; exact List.perm_insertionSort _ _

theorem isort_pairwise (l : List ℕ) : (isort l).Pairwise (· ≤ ·) := by
  rw [isort_eq]; exact List.pairwise_insertionSort _ _

theorem isort_eq_of_perm {l l' : List ℕ} (h : l.Perm l') : isort l = isort l' :=
  List.Perm.eq_of_pairwise (by intro a b _ _ h1 h2; exact le_antisymm h1 h2)
    (isort_pairwise l) (isort_pairwise l')
    ((isort_perm l).trans (h.trans (isort_perm l').symm))

theorem mem_isort {x : ℕ} {l : List ℕ} : x ∈ isort l ↔ x ∈ l := (isort_perm l).mem_iff

theorem mem_dedupS {x : ℕ} {l : List ℕ} : x ∈ dedupS l ↔ x ∈ l := by
  unfold dedupS
  induction l with
  | nil => simp [groupC]
  | cons a l ih =>
    simp only [groupC]
    cases h : groupC l with
    | nil => rw [h] at ih; simp at ih ⊢; simp [ih]
    | cons p r =>
      rw [h] at ih
      obtain ⟨y, c⟩ := p
      by_cases hay : a = y
      · subst hay; simp at ih ⊢; simp [ih]; intro h; exact ih.mp (Or.inl h)
      · simp [hay] at ih ⊢
        simp [ih]

/-! ## `pack` is injective on equal length lists with small entries -/

theorem foldl_pack_inj (a b : List ℕ) (a0 b0 : ℕ) (hl : a.length = b.length)
    (ha : ∀ x ∈ a, x < 524288) (hb : ∀ x ∈ b, x < 524288)
    (h : a.foldl (fun s x => s * 524288 + x) a0 = b.foldl (fun s x => s * 524288 + x) b0) :
    a0 = b0 ∧ a = b := by
  induction a generalizing b a0 b0 with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.foldl_cons] at h
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      obtain ⟨h1, h2⟩ := ih ys (a0 * 524288 + x) (b0 * 524288 + y) (by simpa using hl)
        (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h
      refine ⟨by omega, ?_⟩
      have : x = y := by omega
      rw [this, h2]

theorem pack_inj {a b : List ℕ} (hl : a.length = b.length)
    (ha : ∀ x ∈ a, x < 524288) (hb : ∀ x ∈ b, x < 524288) (h : pack a = pack b) : a = b := by
  unfold pack at h
  rw [← hl] at h
  exact (foldl_pack_inj a b a.length a.length hl ha hb h).2

/-! ## The candidate set -/

/-- The sorted shifts of `S` that put an element of `S` at `0`. -/
def Tset (N : ℕ) (S : List ℕ) : Set (List ℕ) :=
  {t | ∃ x0 ∈ S, t = isort (S.map fun s => (s + N - x0) % N)}

theorem fold_min (cs : List (ℕ × List ℕ)) (b : ℕ × List ℕ) :
    (cs.foldl (fun b c => if c.1 < b.1 then c else b) b) ∈ b :: cs ∧
    ∀ x ∈ b :: cs, (cs.foldl (fun b c => if c.1 < b.1 then c else b) b).1 ≤ x.1 := by
  induction cs generalizing b with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    by_cases hc : c.1 < b.1
    · rw [if_pos hc]
      obtain ⟨h1, h2⟩ := ih c
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp h1 with h | h
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_trans (h2 c (List.mem_cons_self)) hc.le
        · exact h2 x hx
    · rw [if_neg hc]
      obtain ⟨h1, h2⟩ := ih b
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp h1 with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h2 _ (List.mem_cons_self)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact le_trans (h2 b (List.mem_cons_self)) (not_lt.mp hc)
          · exact h2 x (List.mem_cons_of_mem _ hx)

def candPair (N : ℕ) (S : List ℕ) (x0 : ℕ) : ℕ × List ℕ :=
  (pack (isort (S.map fun s => (s + N - x0) % N)), isort (S.map fun s => (s + N - x0) % N))

theorem canonKey_cases (N : ℕ) (S : List ℕ) :
    (S = [] ∧ canonKey N S = (0, [])) ∨
    (∃ t ∈ Tset N S, canonKey N S = (pack t, t) ∧ ∀ t' ∈ Tset N S, pack t ≤ pack t') := by
  have hmem : ∀ y, y ∈ dedupS (isort S) ↔ y ∈ S := fun y => mem_dedupS.trans mem_isort
  unfold canonKey
  cases hd : dedupS (isort S) with
  | nil =>
    left
    refine ⟨?_, by simp⟩
    cases S with
    | nil => rfl
    | cons a S =>
      exfalso
      have := (hmem a).mpr (by simp)
      rw [hd] at this; simp at this
  | cons x0 xs =>
    right
    have hmem2 : ∀ y, y ∈ x0 :: xs ↔ y ∈ S := fun y => by rw [← hd]; exact hmem y
    obtain ⟨h1, h2⟩ := fold_min (xs.map (candPair N S)) (candPair N S x0)
    change ∃ t ∈ Tset N S, (xs.map (candPair N S)).foldl
      (fun b c => if c.1 < b.1 then c else b) (candPair N S x0) = (pack t, t) ∧ _
    have hr1 : ∃ y ∈ x0 :: xs, (xs.map (candPair N S)).foldl
        (fun b c => if c.1 < b.1 then c else b) (candPair N S x0) = candPair N S y := by
      rcases List.mem_cons.mp h1 with h | h
      · exact ⟨x0, by simp, h⟩
      · obtain ⟨y, hy, h⟩ := List.mem_map.mp h
        exact ⟨y, by simp [hy], h.symm⟩
    obtain ⟨y, hy, hry⟩ := hr1
    refine ⟨isort (S.map fun s => (s + N - y) % N), ⟨y, (hmem2 y).mp hy, rfl⟩, hry, ?_⟩
    rintro t' ⟨z, hz, rfl⟩
    have hz' := (hmem2 z).mpr hz
    have hzm : candPair N S z ∈ candPair N S x0 :: xs.map (candPair N S) := by
      rcases List.mem_cons.mp hz' with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
    have := h2 _ hzm
    rw [hry] at this
    exact this

/-! ## Shifts -/

theorem shiftL_length (N t : ℕ) (l : List ℕ) : (shiftL N t l).length = l.length := by
  simp [shiftL]

theorem shiftL_lt {N : ℕ} (hN : 0 < N) (t : ℕ) (l : List ℕ) : ∀ x ∈ shiftL N t l, x < N := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ hN

theorem shiftL_shiftL (N a b : ℕ) (l : List ℕ) : shiftL N a (shiftL N b l) = shiftL N (b + a) l := by
  simp only [shiftL, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s _
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem shiftL_self {N : ℕ} (l : List ℕ) (hl : ∀ s ∈ l, s < N) : shiftL N N l = l := by
  unfold shiftL
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro s hs
  simp [Nat.add_mod_right, Nat.mod_eq_of_lt (hl s hs)]

theorem shiftL_perm {N t : ℕ} {l l' : List ℕ} (h : l.Perm l') : (shiftL N t l).Perm (shiftL N t l') :=
  h.map _

theorem shift_mod_arith (N s x0 t0 : ℕ) (hx : x0 < N) :
    (((s + t0) % N + N - (x0 + t0) % N) % N) = (s + N - x0) % N := by
  have hN : 0 < N := by omega
  obtain ⟨a, ha⟩ : ∃ a, a = (s + t0) % N := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (x0 + t0) % N := ⟨_, rfl⟩
  have hbN : b < N := by rw [hb]; exact Nat.mod_lt _ hN
  have h1 : (N : ℤ) ∣ ((s + t0 : ℕ) : ℤ) - (a : ℤ) := by
    have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (s + t0) N)
    rw [← ha] at this; exact this
  have h2 : (N : ℤ) ∣ ((x0 + t0 : ℕ) : ℤ) - (b : ℤ) := by
    have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (x0 + t0) N)
    rw [← hb] at this; exact this
  rw [← ha, ← hb]
  have key : (a + N - b) ≡ (s + N - x0) [MOD N] := by
    rw [Nat.modEq_iff_dvd]
    have e1 : ((s + N - x0 : ℕ) : ℤ) = (s : ℤ) + N - x0 := by omega
    have e2 : ((a + N - b : ℕ) : ℤ) = (a : ℤ) + N - b := by omega
    rw [e1, e2]
    have : (s : ℤ) + N - x0 - (a + N - b) = (((s + t0 : ℕ) : ℤ) - a) - (((x0 + t0 : ℕ) : ℤ) - b) := by
      push_cast; ring
    rw [this]
    exact dvd_sub h1 h2
  exact key

/-! ## Invariance of the candidate set -/

theorem Tset_perm {N : ℕ} {S S' : List ℕ} (h : S.Perm S') : Tset N S = Tset N S' := by
  ext t
  constructor
  · rintro ⟨x0, hx, rfl⟩
    exact ⟨x0, h.mem_iff.mp hx, isort_eq_of_perm (h.map _)⟩
  · rintro ⟨x0, hx, rfl⟩
    exact ⟨x0, h.mem_iff.mpr hx, isort_eq_of_perm (h.symm.map _)⟩

theorem map_shift_eq {N : ℕ} (t0 : ℕ) (S : List ℕ) (x0 : ℕ) (hx : x0 < N) :
    (shiftL N t0 S).map (fun s => (s + N - (x0 + t0) % N) % N)
      = S.map (fun s => (s + N - x0) % N) := by
  simp only [shiftL, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s _
  exact shift_mod_arith N s x0 t0 hx

theorem Tset_shiftL {N : ℕ} (hN : 0 < N) (t0 : ℕ) (S : List ℕ) (hS : ∀ s ∈ S, s < N) :
    Tset N (shiftL N t0 S) = Tset N S := by
  ext t
  constructor
  · rintro ⟨x0', hx0', rfl⟩
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx0'
    refine ⟨x0, hx0, ?_⟩
    rw [map_shift_eq t0 S x0 (hS x0 hx0)]
  · rintro ⟨x0, hx0, rfl⟩
    refine ⟨(x0 + t0) % N, List.mem_map_of_mem hx0, ?_⟩
    rw [map_shift_eq t0 S x0 (hS x0 hx0)]

theorem Tset_props {N : ℕ} (hN : 0 < N) {S t : List ℕ} (h : t ∈ Tset N S) :
    t.length = S.length ∧ ∀ x ∈ t, x < N := by
  obtain ⟨x0, _, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · rw [(isort_perm _).length_eq]; simp
  · intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (mem_isort.mp hx)
    exact Nat.mod_lt _ hN

theorem canonKey_eq_of_Tset {N : ℕ} (hN : N ≤ 524288) {S S' : List ℕ}
    (hS' : ∀ s ∈ S', s < N) (h : Tset N S = Tset N S') : canonKey N S = canonKey N S' := by
  rcases canonKey_cases N S with ⟨hS0, hc⟩ | ⟨t, ht, hc, hmin⟩ <;>
  rcases canonKey_cases N S' with ⟨hS0', hc'⟩ | ⟨t', ht', hc', hmin'⟩
  · rw [hc, hc']
  · exfalso
    have : t' ∈ Tset N S := h ▸ ht'
    obtain ⟨x0, hx, _⟩ := this
    simp [hS0] at hx
  · exfalso
    have : t ∈ Tset N S' := h ▸ ht
    obtain ⟨x0, hx, _⟩ := this
    simp [hS0'] at hx
  · have htS' : t ∈ Tset N S' := h ▸ ht
    have ht'S : t' ∈ Tset N S := h ▸ ht'
    have hpos : 0 < N := by
      obtain ⟨x0, hx, _⟩ := ht'
      have := hS' x0 hx; omega
    obtain ⟨l1, b1⟩ := Tset_props hpos htS'
    obtain ⟨l2, b2⟩ := Tset_props hpos ht'
    have e : pack t = pack t' := le_antisymm (hmin t' ht'S) (hmin' t htS')
    have : t = t' := pack_inj (by omega) (fun x hx => lt_of_lt_of_le (b1 x hx) hN)
      (fun x hx => lt_of_lt_of_le (b2 x hx) hN) e
    rw [hc, hc', this]

/-! ## T3, parts 1 and 2 -/

theorem canonKey_snd_shift {N : ℕ} {S : List ℕ} (hS : ∀ s ∈ S, s < N) :
    ∃ t, (canonKey N S).2 = isort (shiftL N t S) := by
  rcases canonKey_cases N S with ⟨h0, hc⟩ | ⟨t, ⟨x0, hx0, rfl⟩, hc, _⟩
  · subst h0; exact ⟨0, by simp [hc, shiftL, isort]⟩
  · refine ⟨N - x0, ?_⟩
    rw [hc]
    have := hS x0 hx0
    simp only [shiftL]
    congr 1
    apply List.map_congr_left
    intro s _
    congr 1; omega

theorem canonKey_shiftL {N : ℕ} (hN : 0 < N) (hN' : N ≤ 524288) (t : ℕ) (S : List ℕ)
    (hS : ∀ s ∈ S, s < N) : canonKey N (shiftL N t S) = canonKey N S :=
  canonKey_eq_of_Tset hN' hS (Tset_shiftL hN t S hS)

/-! ## T3, part 3: the key is a rotation invariant -/

theorem canonKey_eq_iff_perm_shift {N : ℕ} (hN : 0 < N) (hN' : N ≤ 524288) {l l' : List ℕ}
    (hl : ∀ s ∈ l, s < N) (hl' : ∀ s ∈ l', s < N) :
    canonKey N l = canonKey N l' ↔ ∃ t, l'.Perm (shiftL N t l) := by
  constructor
  · intro h
    rcases canonKey_cases N l with ⟨h0, hc⟩ | ⟨t, ⟨x0, hx0, rfl⟩, hc, _⟩
    · subst h0
      rcases canonKey_cases N l' with ⟨h0', _⟩ | ⟨t', ht', hc', _⟩
      · subst h0'; exact ⟨0, by simp [shiftL]⟩
      · exfalso
        rw [hc, hc'] at h
        have := (Tset_props hN ht').1
        have h2 : t' = [] := (Prod.mk.inj h.symm).2
        rw [h2] at this
        obtain ⟨x0, hx, _⟩ := ht'
        have := List.length_pos_of_mem hx
        simp_all
    · rcases canonKey_cases N l' with ⟨h0', hc'⟩ | ⟨t', ⟨x0', hx0', rfl⟩, hc', _⟩
      · exfalso
        subst h0'
        rw [hc] at h
        have h2 := (Prod.mk.inj h).2
        have := List.length_pos_of_mem hx0
        have h3 : (isort (List.map (fun s => (s + N - x0) % N) l)).length = 0 := by rw [h2]; rfl
        rw [(isort_perm _).length_eq, List.length_map] at h3
        omega
      · rw [hc, hc'] at h
        have h2 := (Prod.mk.inj h).2
        have hp : (shiftL N (N - x0) l).Perm (shiftL N (N - x0') l') := by
          have e1 : l.map (fun s => (s + N - x0) % N) = shiftL N (N - x0) l := by
            have := hl x0 hx0
            simp only [shiftL]
            apply List.map_congr_left; intro s _; congr 1; omega
          have e2 : l'.map (fun s => (s + N - x0') % N) = shiftL N (N - x0') l' := by
            have := hl' x0' hx0'
            simp only [shiftL]
            apply List.map_congr_left; intro s _; congr 1; omega
          rw [← e1, ← e2]
          have h2p : (isort (List.map (fun s => (s + N - x0) % N) l)).Perm
            (isort (List.map (fun s => (s + N - x0') % N) l')) := by rw [h2]
          exact (isort_perm _).symm.trans (h2p.trans (isort_perm _))
        have h3 : shiftL N x0' (shiftL N (N - x0') l') = l' := by
          rw [shiftL_shiftL]
          have : N - x0' + x0' = N := by have := hl' x0' hx0'; omega
          rw [this, shiftL_self l' hl']
        refine ⟨(N - x0) + x0', ?_⟩
        have h4 := shiftL_perm (N := N) (t := x0') hp.symm
        rw [h3, shiftL_shiftL] at h4
        exact h4
  · rintro ⟨t, ht⟩
    have : canonKey N l' = canonKey N l := by
      have := canonKey_eq_of_Tset (N := N) (S := l') (S' := l) hN' hl
        ((Tset_perm ht).trans (Tset_shiftL hN t l hl))
      exact this
    exact this.symm

/-! ## Rotation equivalence of the sums -/

theorem ofExps_shiftL {N : ℕ} {ζ : ℂ} (hζ : ζ ^ N = 1) (c : ℕ) (l : List ℕ) :
    ofExps ζ (shiftL N c l) = (ofExps ζ l).map (fun x => ζ ^ c * x) := by
  unfold ofExps shiftL
  rw [Multiset.map_coe, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply]
  rw [← pow_eq_pow_mod _ hζ, pow_add, mul_comm]

theorem ofExps_inj {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b : List ℕ}
    (ha : ∀ x ∈ a, x < N) (hb : ∀ x ∈ b, x < N) (h : ofExps ζ a = ofExps ζ b) :
    a.Perm b := by
  unfold ofExps at h
  have hp := Multiset.coe_eq_coe.mp h
  have hinj : Set.InjOn (fun k : ℕ => ζ ^ k) (Set.Iio N) :=
    fun i hi j hj e => hζ.pow_inj hi hj e
  have hleft := hinj.leftInvOn_invFunOn
  have := hp.map (Function.invFunOn (fun k : ℕ => ζ ^ k) (Set.Iio N))
  rw [List.map_map, List.map_map] at this
  have e1 : a.map (Function.invFunOn (fun k : ℕ => ζ ^ k) (Set.Iio N) ∘ fun k : ℕ => ζ ^ k) = a := by
    conv_rhs => rw [← List.map_id a]
    apply List.map_congr_left
    intro x hx
    exact hleft (Set.mem_Iio.mpr (ha x hx))
  have e2 : b.map (Function.invFunOn (fun k : ℕ => ζ ^ k) (Set.Iio N) ∘ fun k : ℕ => ζ ^ k) = b := by
    conv_rhs => rw [← List.map_id b]
    apply List.map_congr_left
    intro x hx
    exact hleft (Set.mem_Iio.mpr (hb x hx))
  rw [e1, e2] at this
  exact this

theorem rotEquiv_iff_perm_shift {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {l l' : List ℕ} (hl : ∀ s ∈ l, s < N) (hl' : ∀ s ∈ l', s < N) :
    RotEquiv (ofExps ζ l) (ofExps ζ l') ↔ ∃ t, l'.Perm (shiftL N t l) := by
  have hN1 : ζ ^ N = 1 := hζ.pow_eq_one
  constructor
  · rintro ⟨z, _, hz⟩
    cases l with
    | nil =>
      have : ofExps ζ l' = 0 := by simpa [ofExps] using hz
      have hl0 : l' = [] := by
        unfold ofExps at this
        have := Multiset.coe_eq_zero _ |>.mp this
        simpa using this
      exact ⟨0, by simp [hl0, shiftL]⟩
    | cons l0 lr =>
      have hmem : z * ζ ^ l0 ∈ ofExps ζ l' := by
        rw [hz]
        exact Multiset.mem_map_of_mem _ (by simp [ofExps])
      obtain ⟨k, hk, hkz⟩ : ∃ k ∈ l', ζ ^ k = z * ζ ^ l0 := by
        unfold ofExps at hmem
        simpa using hmem
      have hzc : z = ζ ^ (k + (N - l0)) := by
        have hl0 := hl l0 (by simp)
        have : ζ ^ l0 * ζ ^ (N - l0) = 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hl0.le]; exact hN1
        rw [pow_add, hkz, mul_assoc, this, mul_one]
      refine ⟨k + (N - l0), ?_⟩
      apply ofExps_inj hζ hl' (shiftL_lt hN _ _)
      rw [ofExps_shiftL hN1, hz, hzc]
  · rintro ⟨t, ht⟩
    refine ⟨ζ ^ t, ⟨N, hN, by rw [← pow_mul, mul_comm, pow_mul, hN1, one_pow]⟩, ?_⟩
    rw [← ofExps_shiftL hN1]
    unfold ofExps
    exact Multiset.coe_eq_coe.mpr (ht.map _)

/-- The form T8 needs: equal canonical keys iff rotation equivalent sums. -/
theorem canonKey_eq_iff_rotEquiv {N : ℕ} (hN : 0 < N) (hN' : N ≤ 524288) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {l l' : List ℕ} (hl : ∀ s ∈ l, s < N) (hl' : ∀ s ∈ l', s < N) :
    canonKey N l = canonKey N l' ↔ RotEquiv (ofExps ζ l) (ofExps ζ l') :=
  (canonKey_eq_iff_perm_shift hN hN' hl hl').trans (rotEquiv_iff_perm_shift hN hζ hl hl').symm

#print axioms canonKey_snd_shift
#print axioms canonKey_shiftL
#print axioms rotEquiv_iff_perm_shift
#print axioms canonKey_eq_iff_rotEquiv

end VanishingSums.Search
