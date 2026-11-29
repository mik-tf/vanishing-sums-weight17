import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T3
import VanishingSums.T5
import VanishingSums.T6b
import VanishingSums.T6c
import VanishingSums.T7a
import VanishingSums.T9a
import VanishingSums.T7d
import VanishingSums.T9b

/-!
# M4, item T9c: the assembly lemma `weight_step`

(`research/vanishing-sums/m4-design.md`, Section 1.3 and Section 9 item 4; `t7-strategy.md`,
Section 5.)  `weight_step` turns the Boolean facts of one weight (plan, tuple jobs, candidate
jobs, soundness jobs, lower-class check, coverage) plus the completeness of the lower weights
into `SoundL`, `CompleteW` and the side facts (`0 ∈ l`, entries `< N17`) of the class list
`Cw.map (unpack w)`.  T7' (`tupJob_complete`) is the explicit hypothesis `T7Prop`.

Convention: `Cw` holds the claimed keys, i.e. `hkey` values `pack L` with `L` the sorted shifted
tuple, so `unpack w k = L.reverse` (a permutation of `L`; nothing here uses the order of a listed
class, only `RotEquiv`, membership of `0` and the bound `< N17`).
-/

namespace VanishingSums.Search

/-- Data check on the groups: `1 ≤ a ≤ w`, `|f0| = a`, `f0` entries divisible by `NmOf`, and the
set-partition list fits in one `BIG` range. -/
def grpOK (N : Nat) (PR : List Nat) (w : Nat) (G : List Grp) : Bool :=
  G.all fun g => 1 ≤ g.a && g.a ≤ w && g.f0.length == g.a &&
    g.f0.all (· % NmOf N PR g.p == 0) && (setParts g.f0).length ≤ BIG

/-- Data check: every stored lower-class list fits in one `BIG` range. -/
def lpLenOK (Lp : List (Nat × List (List Nat))) : Bool := Lp.all fun e => e.2.length ≤ BIG

/-- Data check: every hint is `≤ N` (so that `(s + N - x0) % N` is a rotation). -/
def hintsOK (N : Nat) (T : List TJob) : Bool := T.all fun j => j.hints.all (· ≤ N)

/-- Data check: every class of `Cw` decodes to a list containing `0`. -/
def zeroOK (w : Nat) (Cw : List Nat) : Bool := Cw.all fun k => decide (0 ∈ unpack w k)

/-- The candidate list of the group `(p, a, f0)` (the `C` of its first matching `Grp`). -/
def csOf (G : List Grp) (p a : Nat) (f0 : List Nat) : List (List Nat) :=
  ((G.find? fun g => g.p == p && g.a == a && g.f0 == f0).map (·.C)).getD []

theorem csOf_spec {G : List Grp} {p a : Nat} {f0 : List Nat}
    (h : ∃ g ∈ G, g.p = p ∧ g.a = a ∧ g.f0 = f0) :
    ∃ g ∈ G, g.p = p ∧ g.a = a ∧ g.f0 = f0 ∧ csOf G p a f0 = g.C := by
  obtain ⟨g, hg, h1, h2, h3⟩ := h
  have hs : (G.find? fun g => g.p == p && g.a == a && g.f0 == f0).isSome = true :=
    List.find?_isSome.2 ⟨g, hg, by simp [h1, h2, h3]⟩
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hs
  have hp := List.find?_some hg'
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨a1, a2⟩, a3⟩ := hp
  exact ⟨g', List.mem_of_find?_eq_some hg', a1, a2, a3, by simp [csOf, hg']⟩

theorem mapIdx_const {α β : Type} (f : α → β) (l : List α) :
    l.mapIdx (fun _ x => f x) = l.map f :=
  List.ext_getElem (by simp) (fun i _ _ => by simp)

theorem rawChunk_eq_rawFull (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat))
    (a : Nat) (f0 : List Nat) (hP : (setParts f0).length ≤ BIG) (hc : cls.length ≤ BIG) :
    rawChunk N PR w p cls a f0 0 BIG 0 BIG = rawFull N PR w p cls a f0 := by
  have h1 : ((setParts f0).drop 0).take (BIG - 0) = setParts f0 := by
    rw [List.drop_zero, Nat.sub_zero]; exact List.take_of_length_le hP
  have h2 : (cls.drop 0).take (BIG - 0) = cls := by
    rw [List.drop_zero, Nat.sub_zero]; exact List.take_of_length_le hc
  unfold rawChunk rawFull
  simp only [h1, h2, ite_self]
  congr 1
  funext blocks
  rw [mapIdx_const (fun P => ecand N (N / 2) (NmOf N PR p) cls P (bmaxOf w p a)) blocks]

theorem mem_allF0_p {N : Nat} {PR : List Nat} {w p a : Nat} {f0 : List Nat}
    (h : (p, a, f0) ∈ allF0 N PR w) : p ∈ PR ∧ 3 ≤ p ∧ p ≤ w := by
  unfold allF0 at h
  simp only [List.mem_flatMap, List.mem_filter, List.mem_filterMap, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨p', ⟨hp', hp3, hpw⟩, a0, _, tail, _, hs⟩ := h
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, -⟩ := hs
    exact ⟨hp', hp3, hpw⟩
  · simp at hs

theorem chkL_mem_h (N : Nat) : ∀ (hs : List (List Nat)) (xs ks : List Nat),
    chkL N hs xs ks = true → ∀ h ∈ hs, ∃ x ∈ xs, ∃ k ∈ ks, hkey N h x = k
  | [], _, _, _, h, hh => absurd hh (by simp)
  | h' :: hs, [], _, hc, _, _ => by simp [chkL] at hc
  | h' :: hs, x :: xs, [], hc, _, _ => by simp [chkL] at hc
  | h' :: hs, x :: xs, k :: ks, hc, h, hh => by
    simp only [chkL, Bool.and_eq_true, beq_iff_eq] at hc
    rcases List.mem_cons.1 hh with rfl | hh
    · exact ⟨x, by simp, k, by simp, hc.1⟩
    · obtain ⟨x', hx', k', hk', e⟩ := chkL_mem_h N hs xs ks hc.2 h hh
      exact ⟨x', by simp [hx'], k', by simp [hk'], e⟩

theorem chkL_mem_k (N : Nat) : ∀ (hs : List (List Nat)) (xs ks : List Nat),
    chkL N hs xs ks = true → ∀ k ∈ ks, ∃ h ∈ hs, ∃ x ∈ xs, hkey N h x = k := by
  intro hs
  induction hs with
  | nil => intro xs ks hc k hk; cases xs <;> cases ks <;> simp [chkL] at hc hk
  | cons h' hs ih =>
    intro xs ks hc k hk
    cases xs with
    | nil => simp [chkL] at hc
    | cons x xs =>
      cases ks with
      | nil => simp [chkL] at hc
      | cons k' ks =>
        simp only [chkL, Bool.and_eq_true, beq_iff_eq] at hc
        rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨h', by simp, x, by simp, hc.1⟩
        · obtain ⟨h, hh, x', hx', e⟩ := ih xs ks hc.2 k hk
          exact ⟨h, by simp [hh], x', by simp [hx'], e⟩

theorem sTile_cover (n : Nat) : ∀ (L : List (Nat × Nat)) (i : Nat), sTile n i L = true →
    ∀ k, i ≤ k → k < n → ∃ u ∈ L, u.1 ≤ k ∧ k < u.2
  | [], i, h, k, hik, hkn => by simp [sTile] at h; omega
  | (i0, i1) :: r, i, h, k, hik, hkn => by
    simp only [sTile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    by_cases hk : k < i1
    · exact ⟨(i0, i1), by simp, by omega, hk⟩
    · obtain ⟨u, hu, hu'⟩ := sTile_cover n r i1 h3 k (by omega) hkn
      exact ⟨u, by simp [hu], hu'⟩

/-- The metadata facts `planOK` provides. -/
theorem planOK_parts {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (h : planOK N PR w G T K S = true) :
    (G.map fun g => (g.p, g.a, g.f0)) = allF0 N PR w ∧
    (∀ g ∈ G, g.C.length ≤ BIG ∧ g.split.wf (g.p - 1) 1 0 BIG = true) ∧
    (T.map fun j => (j.p, j.a, j.f0, j.C, j.pre, j.lo, j.hi)) =
      (G.flatMap fun g => (g.split.jobs [] 0 BIG).map fun x =>
        (g.p, g.a, g.f0, g.C, x.1, x.2.1, x.2.2)) ∧
    (∀ g ∈ G,
      (((∀ j ∈ K.filter (fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0), j.C = g.C) ∧
        (∀ j ∈ S.filter (fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0), j.C = g.C)) ∧
        cTile 0 0 ((K.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0).map
          fun j => (j.b0, j.b1, j.c0, j.c1)) = true) ∧
        sTile g.C.length 0 ((S.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0).map
          fun j => (j.i0, j.i1)) = true) := by
  unfold planOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h6⟩

/-! ## Definitions and the T7' hypothesis -/

/-- Every listed class is minimal vanishing of weight `w`. -/
def SoundL (ζ : ℂ) (L : List (List Nat)) (w : Nat) : Prop :=
  ∀ l ∈ L, IsMinimalVanishing (ofExps ζ l) ∧ l.length = w

/-- Every minimal vanishing sum of weight `w` is a rotation of a listed class. -/
def CompleteW (ζ : ℂ) (L : List (List Nat)) (w : Nat) : Prop :=
  ∀ s : Multiset ℂ, IsMinimalVanishing s → weight s = w → ∃ l ∈ L, RotEquiv (ofExps ζ l) s

/-- T7' (`t7-strategy.md` Section 5.2), the explicit hypothesis of `weight_step`. -/
def T7Prop : Prop :=
  ∀ (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ) (hw3 : 3 ≤ w) (hw : w ≤ 17)
    (Lp : List (Nat × List (List Nat))) (Cs : Nat → Nat → List Nat → List (List Nat))
    (hcls : ∀ p ∈ PR17, 3 ≤ p → p ≤ w → ∀ Y : Multiset ℂ, IsMinimalVanishing Y →
        Multiset.card Y + (p - 2) ≤ w → (∀ z ∈ Y, z ^ (N17 / NMOf N17 PR17 p) = 1) →
        ∃ S ∈ clsAt Lp p, 0 ∈ S ∧ (∀ x ∈ S, x < N17) ∧ RotEquiv (ofExps ζ S) Y)
    (hC : ∀ g0 ∈ allF0 N17 PR17 w,
        ∀ g ∈ rawFull N17 PR17 w g0.1 (clsAt Lp g0.1) g0.2.1 g0.2.2,
          candOk N17 PR17 g0.1 g0.2.1 g0.2.2 g = true → g ∈ Cs g0.1 g0.2.1 g0.2.2)
    (hBIG : ∀ g0 ∈ allF0 N17 PR17 w, (Cs g0.1 g0.2.1 g0.2.2).length ≤ BIG)
    (s : Multiset ℂ) (hs : IsMinimalVanishing s) (hsw : Multiset.card s = w),
    ∃ g0 ∈ allF0 N17 PR17 w,
      ∃ h ∈ tupJob N17 PR17 w g0.1 g0.2.1 g0.2.2 (Cs g0.1 g0.2.1 g0.2.2) [] 0 BIG,
        RotEquiv (ofExps ζ h) s

theorem t7Prop_holds : T7Prop := fun ζ hζ w hw3 hw Lp Cs hcls hC hBIG s hs hsw =>
  tupJob_complete ζ hζ w hw3 hw Lp Cs hcls hC hBIG s hs hsw

/-! ## Rotation by the hint, and the T5 wrapper -/

theorem rot_shift (N : Nat) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (h : List Nat)
    (x0 : Nat) (hx0 : x0 ≤ N) :
    RotEquiv (ofExps ζ h) (ofExps ζ (isort (h.map fun s => (s + N - x0) % N))) := by
  have hζ1 : ζ ^ N = 1 := hζ.pow_eq_one
  rw [ofExps_perm ζ (isort_perm _)]
  have e : (h.map fun s => (s + N - x0) % N) = shiftL N (N - x0) h := by
    unfold shiftL
    apply List.map_congr_left
    intro s _
    congr 1
    omega
  rw [e, ofExps_shiftL hζ1]
  exact ⟨ζ ^ (N - x0), ⟨N, hN, by rw [← pow_mul, mul_comm, pow_mul, hζ1, one_pow]⟩, rfl⟩

theorem PR17_nodup : PR17.Nodup := by decide

theorem PR17_prime : ∀ q ∈ PR17, q.Prime := by
  intro q hq
  rcases mem_PR17_cases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem N17_lt : N17 < 2 ^ 19 := by unfold N17; norm_num

theorem grp_sound (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w p a : Nat) (f0 : List Nat)
    (C : List (List Nat)) (pre : List Nat) (lo hi : Nat) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    (ha1 : 1 ≤ a) (haw : a ≤ w) (hlen0 : f0.length = a)
    (hf0 : f0.all (· % NmOf N17 PR17 p == 0) = true)
    (hC : ∀ g ∈ C, candOk N17 PR17 p a f0 g = true) (h : List Nat)
    (hh : h ∈ tupJob N17 PR17 w p a f0 C pre lo hi) (x0 : Nat) (hx0 : x0 ≤ N17) :
    IsMinimalVanishing (ofExps ζ (isort (h.map fun s => (s + N17 - x0) % N17))) ∧
      (isort (h.map fun s => (s + N17 - x0) % N17)).length = w :=
  tupJob_hkey_sound N17 PR17 w p a f0 C pre lo hi ζ hζ (by decide) PR17_nodup PR17_prime hp
    (Dvd.intro_left _ (N17_eq_shift hp).symm) (Dvd.intro_left _ (N17_eq_mul hp h3).symm)
    ha1 haw hlen0 hf0 hC h hh x0 hx0

/-! ## Plan unpacking -/

theorem grp_mem_allF0 {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (hplan : planOK N PR w G T K S = true) {g : Grp}
    (hg : g ∈ G) : (g.p, g.a, g.f0) ∈ allF0 N PR w := by
  obtain ⟨h1, -⟩ := planOK_parts hplan
  rw [← h1]
  exact List.mem_map.2 ⟨g, hg, rfl⟩

theorem mem_G_of_allF0 {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (hplan : planOK N PR w G T K S = true)
    {g0 : Nat × Nat × List Nat} (h : g0 ∈ allF0 N PR w) :
    ∃ g ∈ G, g.p = g0.1 ∧ g.a = g0.2.1 ∧ g.f0 = g0.2.2 := by
  obtain ⟨h1, -⟩ := planOK_parts hplan
  rw [← h1] at h
  obtain ⟨g, hg, e⟩ := List.mem_map.1 h
  subst e
  exact ⟨g, hg, rfl, rfl, rfl⟩

theorem T_group {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (hplan : planOK N PR w G T K S = true) {j : TJob}
    (hj : j ∈ T) : ∃ g ∈ G, j.p = g.p ∧ j.a = g.a ∧ j.f0 = g.f0 ∧ j.C = g.C := by
  obtain ⟨-, -, h3, -⟩ := planOK_parts hplan
  have : (j.p, j.a, j.f0, j.C, j.pre, j.lo, j.hi) ∈
      T.map fun j => (j.p, j.a, j.f0, j.C, j.pre, j.lo, j.hi) := List.mem_map.2 ⟨j, hj, rfl⟩
  rw [h3] at this
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at this
  obtain ⟨g, hg, x, hx, e1, e2, e3, e4, -⟩ := this
  exact ⟨g, hg, e1.symm, e2.symm, e3.symm, e4.symm⟩

theorem G_job {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (hplan : planOK N PR w G T K S = true) {g : Grp}
    (hg : g ∈ G) {job : List Nat × Nat × Nat} (hjob : job ∈ g.split.jobs [] 0 BIG) :
    ∃ j ∈ T, j.p = g.p ∧ j.a = g.a ∧ j.f0 = g.f0 ∧ j.C = g.C ∧ j.pre = job.1 ∧
      j.lo = job.2.1 ∧ j.hi = job.2.2 := by
  obtain ⟨-, -, h3, -⟩ := planOK_parts hplan
  have : (g.p, g.a, g.f0, g.C, job.1, job.2.1, job.2.2) ∈
      G.flatMap fun g => (g.split.jobs [] 0 BIG).map fun x =>
        (g.p, g.a, g.f0, g.C, x.1, x.2.1, x.2.2) :=
    List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨job, hjob, rfl⟩⟩
  rw [← h3] at this
  obtain ⟨j, hj, e⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  exact ⟨j, hj, e1, e2, e3, e4, e5, e6, e7⟩

theorem grp_info {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} (hgrp : grpOK N PR w G = true)
    {g : Grp} (hg : g ∈ G) :
    1 ≤ g.a ∧ g.a ≤ w ∧ g.f0.length = g.a ∧
      g.f0.all (· % NmOf N PR g.p == 0) = true ∧ (setParts g.f0).length ≤ BIG := by
  have := List.all_eq_true.1 hgrp g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, h5⟩

theorem grp_candOk {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (hplan : planOK N PR w G T K S = true)
    (hS : S.all (sjobOK N PR) = true) {g : Grp} (hg : g ∈ G) :
    ∀ c ∈ g.C, candOk N PR g.p g.a g.f0 c = true := by
  obtain ⟨-, -, -, h4⟩ := planOK_parts hplan
  obtain ⟨⟨⟨-, hSC⟩, -⟩, hsT⟩ := h4 g hg
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨u, hu, hu1, hu2⟩ := sTile_cover _ _ 0 hsT k (Nat.zero_le _) hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
  obtain ⟨hjS, hjc⟩ := List.mem_filter.1 hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hjc
  obtain ⟨⟨e1, e2⟩, e3⟩ := hjc
  have hjC : j.C = g.C := by
    exact hSC j (List.mem_filter.2 ⟨hjS, by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨e1, e2⟩, e3⟩⟩)
  have hj1 := List.all_eq_true.1 hS j hjS
  unfold sjobOK candSound at hj1
  have hmem : g.C[k] ∈ (j.C.drop j.i0).take (j.i1 - j.i0) := by
    rw [mem_slice]
    exact ⟨k, hu1, hu2, by rw [hjC]; exact hk, by simp [hjC]⟩
  have := List.all_eq_true.1 hj1 _ hmem
  rw [e1, e2, e3] at this
  exact this

theorem clsAt_len {Lp : List (Nat × List (List Nat))} (h : lpLenOK Lp = true) (p : Nat) :
    (clsAt Lp p).length ≤ BIG := by
  unfold clsAt
  cases hf : Lp.find? (·.1 == p) with
  | none => simp
  | some e =>
    have := (List.all_eq_true.1 h) e (List.mem_of_find?_eq_some hf)
    simpa using this

theorem grp_compl {N : Nat} {PR : List Nat} {w : Nat} {Lp : List (Nat × List (List Nat))}
    {G : List Grp} {T : List TJob} {K : List CJob} {S : List SJob}
    (hplan : planOK N PR w G T K S = true) (hS : S.all (sjobOK N PR) = true)
    (hK : K.all (cjobOK N PR w Lp) = true) (hlp : lpLenOK Lp = true) (hN : N < 2 ^ 19)
    {g : Grp} (hg : g ∈ G) (hP : (setParts g.f0).length ≤ BIG) :
    ∀ gr ∈ rawFull N PR w g.p (clsAt Lp g.p) g.a g.f0,
      candOk N PR g.p g.a g.f0 gr = true → gr ∈ g.C := by
  intro gr hgr hok
  obtain ⟨-, -, -, h4⟩ := planOK_parts hplan
  obtain ⟨⟨⟨hKC, -⟩, hcT⟩, -⟩ := h4 g hg
  have hc := clsAt_len hlp g.p
  rw [← rawChunk_eq_rawFull N PR w g.p (clsAt Lp g.p) g.a g.f0 hP hc] at hgr
  have hacc := rawChunk_accepted_jobs N PR w Lp g.p g.a g.f0 g.C hP hc
    (K.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0) (by
      intro j hj
      obtain ⟨hjK, hjc⟩ := List.mem_filter.1 hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hjc
      obtain ⟨⟨e1, e2⟩, e3⟩ := hjc
      exact ⟨e1, e2, e3, hKC j hj⟩) hcT (by
      intro j hj
      exact List.all_eq_true.1 hK j (List.mem_filter.1 hj).1) gr hgr hok
  obtain ⟨c, hc', hcg⟩ := List.mem_map.1 hacc
  have hcok := candOk_props (grp_candOk hplan hS hg c hc')
  have hgok := candOk_props hok
  have : c = gr := pack_inj_all c gr
    (fun x hx => lt_trans (hcok.1 x hx) hN) (fun x hx => lt_trans (hgok.1 x hx) hN) hcg
  rw [← this]; exact hc'

/-! ## `hcls` from the lower weights -/

theorem hcls_of (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ) (Lb : List (List Nat))
    (Lp : List (Nat × List (List Nat)))
    (hlow : ∀ c, 2 ≤ c → c < w → CompleteW ζ Lb c) (h0 : ∀ l ∈ Lb, 0 ∈ l)
    (hLbN : ∀ l ∈ Lb, ∀ x ∈ l, x < N17) (hlp : lpOK N17 PR17 w Lp Lb = true) :
    ∀ p ∈ PR17, 3 ≤ p → p ≤ w → ∀ Y : Multiset ℂ, IsMinimalVanishing Y →
        Multiset.card Y + (p - 2) ≤ w → (∀ z ∈ Y, z ^ (N17 / NMOf N17 PR17 p) = 1) →
        ∃ S ∈ clsAt Lp p, 0 ∈ S ∧ (∀ x ∈ S, x < N17) ∧ RotEquiv (ofExps ζ S) Y := by
  intro p hp h3 hpw Y hY hcard hmu
  have h2 := minimal_card_two hY
  obtain ⟨l, hl, hrot⟩ := hlow (Multiset.card Y) h2 (by omega) Y hY rfl
  have hmu' : ∀ z ∈ Y, z ^ mpOf PR17 p = 1 := by
    intro z hz
    have := hmu z hz
    rwa [N17_div_NMOf hp h3] at this
  have hdiv := rot_mu ζ hζ (Dvd.intro_left _ (N17_eq_mul hp h3).symm) (h0 l hl) (hLbN l hl)
    hmu' hrot
  have hlen : l.length = Multiset.card Y := by
    have := card_of_rotEquiv hrot
    rw [card_ofExps] at this
    omega
  have hpf : p ∈ PR17.filter fun p => 3 ≤ p && p ≤ w :=
    List.mem_filter.2 ⟨hp, by simp [h3, hpw]⟩
  have hE : clsAt Lp p = clsOf N17 PR17 w p Lb := beq_iff_eq.1 (List.all_eq_true.1 hlp p hpf)
  refine ⟨l, ?_, h0 l hl, hLbN l hl, hrot⟩
  rw [hE]
  unfold clsOf
  refine List.mem_filter.2 ⟨hl, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨by omega, by omega⟩, fun x hx => ?_⟩
  rw [NMOf_eq_NmOf hp h3]
  exact Nat.mod_eq_zero_of_dvd (hdiv x hx)

/-! ## One listed tuple -/

theorem shift_lt (h : List Nat) (x0 : Nat) :
    ∀ y ∈ isort (h.map fun s => (s + N17 - x0) % N17), y < N17 := by
  intro y hy
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ((isort_perm _).subset hy)
  exact Nat.mod_lt _ (by unfold N17; norm_num)

theorem tjob_sound {w : Nat} {G : List Grp} {T : List TJob} {K : List CJob} {S : List SJob}
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17)
    (hplan : planOK N17 PR17 w G T K S = true) (hS : S.all (sjobOK N17 PR17) = true)
    (hgrp : grpOK N17 PR17 w G = true) (hint : hintsOK N17 T = true)
    {j : TJob} (hj : j ∈ T) {h : List Nat}
    (hh : h ∈ tupJob N17 PR17 w j.p j.a j.f0 j.C j.pre j.lo j.hi) {x : Nat} (hx : x ∈ j.hints) :
    IsMinimalVanishing (ofExps ζ (isort (h.map fun s => (s + N17 - x) % N17))) ∧
      (isort (h.map fun s => (s + N17 - x) % N17)).length = w := by
  obtain ⟨g, hg, e1, e2, e3, e4⟩ := T_group hplan hj
  rw [e1, e2, e3, e4] at hh
  obtain ⟨ha1, haw, hlen0, hf0, -⟩ := grp_info hgrp hg
  obtain ⟨hpR, h3, -⟩ := mem_allF0_p (grp_mem_allF0 hplan hg)
  have hxN : x ≤ N17 := by
    have := List.all_eq_true.1 (List.all_eq_true.1 hint j hj) x hx
    simpa using this
  exact grp_sound ζ hζ w g.p g.a g.f0 g.C j.pre j.lo j.hi hpR h3 ha1 haw hlen0 hf0
    (grp_candOk hplan hS hg) h hh x hxN

theorem unpack_hkey (w : Nat) (h : List Nat) (x : Nat)
    (hlen : (isort (h.map fun s => (s + N17 - x) % N17)).length = w) :
    unpack w (hkey N17 h x) = (isort (h.map fun s => (s + N17 - x) % N17)).reverse := by
  subst hlen
  exact unpack_pack _ (fun y hy => lt_trans (shift_lt h x y hy) N17_lt)

theorem csOf_eq {N : Nat} {PR : List Nat} {w : Nat} {G : List Grp} {T : List TJob}
    {K : List CJob} {S : List SJob} (hplan : planOK N PR w G T K S = true)
    {p a : Nat} {f0 : List Nat} (hg0 : (p, a, f0) ∈ allF0 N PR w) :
    ∃ g ∈ G, g.p = p ∧ g.a = a ∧ g.f0 = f0 ∧ csOf G p a f0 = g.C := by
  obtain ⟨g, hg, h1, h2, h3⟩ := mem_G_of_allF0 hplan hg0
  exact csOf_spec ⟨g, hg, h1, h2, h3⟩

/-! ## The assembly lemma -/

theorem weight_step (hT7 : T7Prop) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ)
    (hw3 : 3 ≤ w) (hw : w ≤ 17) (Lb : List (List Nat))
    (hlow : ∀ c, 2 ≤ c → c < w → CompleteW ζ Lb c) (h0 : ∀ l ∈ Lb, 0 ∈ l)
    (hLbN : ∀ l ∈ Lb, ∀ x ∈ l, x < N17)
    (Lp : List (Nat × List (List Nat))) (G : List Grp) (T : List TJob) (K : List CJob)
    (S : List SJob) (Cw : List Nat)
    (hlp : lpOK N17 PR17 w Lp Lb = true)
    (hplan : planOK N17 PR17 w G T K S = true)
    (hT : T.all (tjobOK N17 PR17 w) = true) (hK : K.all (cjobOK N17 PR17 w Lp) = true)
    (hS : S.all (sjobOK N17 PR17) = true)
    (hgrp : grpOK N17 PR17 w G = true) (hlpl : lpLenOK Lp = true)
    (hint : hintsOK N17 T = true) (hz : zeroOK w Cw = true)
    (hcovk : ∀ k, k ∈ T.flatMap (·.keys) ↔ k ∈ Cw) :
    SoundL ζ (Cw.map (unpack w)) w ∧ CompleteW ζ (Cw.map (unpack w)) w ∧
      (∀ l ∈ Cw.map (unpack w), 0 ∈ l) ∧ (∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) := by
  -- every claimed key comes from a listed tuple
  have keyinfo : ∀ k ∈ Cw, ∃ L : List Nat, unpack w k = L.reverse ∧
      IsMinimalVanishing (ofExps ζ L) ∧ L.length = w ∧ ∀ y ∈ L, y < N17 := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := List.mem_flatMap.1 ((hcovk k).2 hk)
    have hc := List.all_eq_true.1 hT j hj
    unfold tjobOK at hc
    obtain ⟨h, hh, x, hx, e⟩ := chkL_mem_k N17 _ _ _ hc k hkj
    obtain ⟨hmin, hlen⟩ := tjob_sound ζ hζ hplan hS hgrp hint hj hh hx
    refine ⟨_, ?_, hmin, hlen, shift_lt h x⟩
    rw [← e]
    exact unpack_hkey w h x hlen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    obtain ⟨L, e, hmin, hlen, -⟩ := keyinfo k hk
    rw [e, ofExps_perm ζ (List.reverse_perm L), List.length_reverse]
    exact ⟨hmin, hlen⟩
  · intro s hs hsw
    have hsw' : Multiset.card s = w := hsw
    have hcls := hcls_of ζ hζ w Lb Lp hlow h0 hLbN hlp
    have hC : ∀ g0 ∈ allF0 N17 PR17 w,
        ∀ g ∈ rawFull N17 PR17 w g0.1 (clsAt Lp g0.1) g0.2.1 g0.2.2,
          candOk N17 PR17 g0.1 g0.2.1 g0.2.2 g = true →
            g ∈ csOf G g0.1 g0.2.1 g0.2.2 := by
      rintro ⟨p, a, f0⟩ hg0 gr hgr hok
      obtain ⟨g, hg, rfl, rfl, rfl, hcs⟩ := csOf_eq hplan hg0
      rw [hcs]
      exact grp_compl hplan hS hK hlpl N17_lt hg (grp_info hgrp hg).2.2.2.2 gr hgr hok
    have hBIG : ∀ g0 ∈ allF0 N17 PR17 w, (csOf G g0.1 g0.2.1 g0.2.2).length ≤ BIG := by
      rintro ⟨p, a, f0⟩ hg0
      obtain ⟨g, hg, rfl, rfl, rfl, hcs⟩ := csOf_eq hplan hg0
      rw [hcs]
      exact (planOK_parts hplan).2.1 g hg |>.1
    obtain ⟨⟨p, a, f0⟩, hg0, h, hh, hrot⟩ :=
      hT7 ζ hζ w hw3 hw Lp (csOf G) hcls hC hBIG s hs hsw'
    obtain ⟨g, hg, rfl, rfl, rfl, hcs⟩ := csOf_eq hplan hg0
    have hh' : h ∈ tupJob N17 PR17 w g.p g.a g.f0 g.C [] 0 BIG := by
      rw [← hcs]; exact hh
    obtain ⟨hlenC, hwf⟩ := (planOK_parts hplan).2.1 g hg
    obtain ⟨job, hjob, hhj⟩ := tupJob_cover N17 PR17 w g.p g.a g.f0 g.C hlenC g.split hwf h hh'
    obtain ⟨j, hj, e1, e2, e3, e4, e5, e6, e7⟩ := G_job hplan hg hjob
    have hhj' : h ∈ tupJob N17 PR17 w j.p j.a j.f0 j.C j.pre j.lo j.hi := by
      rw [e1, e2, e3, e4, e5, e6, e7]; exact hhj
    have hc := List.all_eq_true.1 hT j hj
    unfold tjobOK at hc
    obtain ⟨x, hx, k, hk, e⟩ := chkL_mem_h N17 _ _ _ hc h hhj'
    have hkCw : k ∈ Cw := (hcovk k).1 (List.mem_flatMap.2 ⟨j, hj, hk⟩)
    obtain ⟨-, hlen⟩ := tjob_sound ζ hζ hplan hS hgrp hint hj hhj' hx
    have hxN : x ≤ N17 := by
      have := List.all_eq_true.1 (List.all_eq_true.1 hint j hj) x hx
      simpa using this
    refine ⟨unpack w k, List.mem_map.2 ⟨k, hkCw, rfl⟩, ?_⟩
    rw [← e, unpack_hkey w h x hlen, ofExps_perm ζ (List.reverse_perm _)]
    exact rotEquiv_trans (rotEquiv_symm (rot_shift N17 ζ hζ (by unfold N17; norm_num) h x hxN))
      hrot
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact of_decide_eq_true (List.all_eq_true.1 hz k hk)
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    obtain ⟨L, e, -, -, hb⟩ := keyinfo k hk
    rw [e]
    intro y hy
    exact hb y (List.mem_reverse.1 hy)

theorem weight_step' (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ)
    (hw3 : 3 ≤ w) (hw : w ≤ 17) (Lb : List (List Nat))
    (hlow : ∀ c, 2 ≤ c → c < w → CompleteW ζ Lb c) (h0 : ∀ l ∈ Lb, 0 ∈ l)
    (hLbN : ∀ l ∈ Lb, ∀ x ∈ l, x < N17)
    (Lp : List (Nat × List (List Nat))) (G : List Grp) (T : List TJob) (K : List CJob)
    (S : List SJob) (Cw : List Nat)
    (hlp : lpOK N17 PR17 w Lp Lb = true)
    (hplan : planOK N17 PR17 w G T K S = true)
    (hT : T.all (tjobOK N17 PR17 w) = true) (hK : K.all (cjobOK N17 PR17 w Lp) = true)
    (hS : S.all (sjobOK N17 PR17) = true)
    (hgrp : grpOK N17 PR17 w G = true) (hlpl : lpLenOK Lp = true)
    (hint : hintsOK N17 T = true) (hz : zeroOK w Cw = true)
    (hcovk : ∀ k, k ∈ T.flatMap (·.keys) ↔ k ∈ Cw) :
    SoundL ζ (Cw.map (unpack w)) w ∧ CompleteW ζ (Cw.map (unpack w)) w ∧
      (∀ l ∈ Cw.map (unpack w), 0 ∈ l) ∧ (∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) :=
  weight_step t7Prop_holds ζ hζ w hw3 hw Lb hlow h0 hLbN Lp G T K S Cw hlp hplan hT hK hS hgrp
    hlpl hint hz hcovk

/-- Chunk form of the coverage hypothesis (the T9b `coverage` corollary). -/
theorem weight_step_chunks (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ)
    (hw3 : 3 ≤ w) (hw : w ≤ 17) (Lb : List (List Nat))
    (hlow : ∀ c, 2 ≤ c → c < w → CompleteW ζ Lb c) (h0 : ∀ l ∈ Lb, 0 ∈ l)
    (hLbN : ∀ l ∈ Lb, ∀ x ∈ l, x < N17)
    (Lp : List (Nat × List (List Nat))) (G : List Grp) (T : List TJob) (K : List CJob)
    (S : List SJob) (Cw : List Nat)
    (hlp : lpOK N17 PR17 w Lp Lb = true)
    (hplan : planOK N17 PR17 w G T K S = true)
    (hT : T.all (tjobOK N17 PR17 w) = true) (hK : K.all (cjobOK N17 PR17 w Lp) = true)
    (hS : S.all (sjobOK N17 PR17) = true)
    (hgrp : grpOK N17 PR17 w G = true) (hlpl : lpLenOK Lp = true)
    (hint : hintsOK N17 T = true) (hz : zeroOK w Cw = true)
    (ts : List Nat) (hts : ts.head? = some 0)
    (hcov : ∀ c ∈ chunksOf ts, covChunk (T.flatMap (·.keys)) c.1 c.2 Cw = true) :
    SoundL ζ (Cw.map (unpack w)) w ∧ CompleteW ζ (Cw.map (unpack w)) w ∧
      (∀ l ∈ Cw.map (unpack w), 0 ∈ l) ∧ (∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) :=
  weight_step' ζ hζ w hw3 hw Lb hlow h0 hLbN Lp G T K S Cw hlp hplan hT hK hS hgrp hlpl hint hz
    (coverage (T.flatMap (·.keys)) Cw ts hts hcov)

/-! ## Lower-weight bookkeeping and helpers for the generated modules -/

theorem chunks_idx_lt {α : Type} {l : List α} {i : ℕ} {c : α} (h : l[i]? = some c) :
    i < l.length := (List.getElem?_eq_some_iff.1 h).1

theorem all_flatten_of {α : Type} (f : α → Bool) (Ps : List (List α))
    (h : ∀ P ∈ Ps, P.all f = true) : Ps.flatten.all f = true := by
  rw [List.all_flatten]
  exact List.all_eq_true.2 (fun P hP => h P hP)

/-- The facts about `Lb` that `weight_step` consumes for weight `w`. -/
def LbFacts (ζ : ℂ) (w : Nat) (Lb : List (List Nat)) : Prop :=
  (∀ c, 2 ≤ c → c < w → CompleteW ζ Lb c) ∧ (∀ l ∈ Lb, 0 ∈ l) ∧
    (∀ l ∈ Lb, ∀ x ∈ l, x < N17)

theorem lbFacts_two (ζ : ℂ) : LbFacts ζ 2 [] :=
  ⟨fun c h1 h2 => absurd h2 (by omega), by simp, by simp⟩

theorem lbFacts_step (ζ : ℂ) (w : Nat) (Lb Lw : List (List Nat)) (hL : LbFacts ζ w Lb)
    (hs : SoundL ζ Lw w ∧ CompleteW ζ Lw w ∧ (∀ l ∈ Lw, 0 ∈ l) ∧ (∀ l ∈ Lw, ∀ x ∈ l, x < N17)) :
    LbFacts ζ (w + 1) (Lb ++ Lw) := by
  obtain ⟨h1, h0, hN⟩ := hL
  obtain ⟨-, hc, hz, hb⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro c hc2 hcw s hs hsw
    by_cases hlt : c < w
    · obtain ⟨l, hl, hr⟩ := h1 c hc2 hlt s hs hsw
      exact ⟨l, List.mem_append_left _ hl, hr⟩
    · have : c = w := by omega
      subst this
      obtain ⟨l, hl, hr⟩ := hc s hs hsw
      exact ⟨l, List.mem_append_right _ hl, hr⟩
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact h0 l h
    · exact hz l h
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hN l h
    · exact hb l h

/-- `weight_step'` with the lower-weight data bundled as `LbFacts`. -/
theorem weight_step_lb (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ)
    (hw3 : 3 ≤ w) (hw : w ≤ 17) (Lb : List (List Nat)) (hLb : LbFacts ζ w Lb)
    (Lp : List (Nat × List (List Nat))) (G : List Grp) (T : List TJob) (K : List CJob)
    (S : List SJob) (Cw : List Nat)
    (hlp : lpOK N17 PR17 w Lp Lb = true)
    (hplan : planOK N17 PR17 w G T K S = true)
    (hT : T.all (tjobOK N17 PR17 w) = true) (hK : K.all (cjobOK N17 PR17 w Lp) = true)
    (hS : S.all (sjobOK N17 PR17) = true)
    (hgrp : grpOK N17 PR17 w G = true) (hlpl : lpLenOK Lp = true)
    (hint : hintsOK N17 T = true) (hz : zeroOK w Cw = true)
    (hcovk : ∀ k, k ∈ T.flatMap (·.keys) ↔ k ∈ Cw) :
    SoundL ζ (Cw.map (unpack w)) w ∧ CompleteW ζ (Cw.map (unpack w)) w ∧
      (∀ l ∈ Cw.map (unpack w), 0 ∈ l) ∧ (∀ l ∈ Cw.map (unpack w), ∀ x ∈ l, x < N17) :=
  weight_step' ζ hζ w hw3 hw Lb hLb.1 hLb.2.1 hLb.2.2 Lp G T K S Cw hlp hplan hT hK hS hgrp hlpl
    hint hz hcovk

#print axioms weight_step
#print axioms weight_step'
#print axioms weight_step_chunks
#print axioms chunks_idx_lt
#print axioms weight_step_lb
#print axioms lbFacts_step
#print axioms all_flatten_of
#print axioms grp_compl
#print axioms grp_candOk

end VanishingSums.Search
