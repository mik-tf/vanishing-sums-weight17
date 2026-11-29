import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T3
import VanishingSums.T12
import VanishingSums.T6
import VanishingSums.T6b
import VanishingSums.T7a
import VanishingSums.T7b
import VanishingSums.T7c

/-!
# M3, item T7d: `tupJob_complete` (T7'), the last step of the completeness proof
(`research/vanishing-sums/t7-strategy.md`, Section 5)

* `rawFull` (Section 5.1), `keyFn` (the claimed-key function `tupJob` uses).
* `candOk_of`, `f0Ok_of`, `mem_allF0`: the checks of `Cert` accept the true data.
* `tupJob_complete`: every minimal vanishing sum of weight `w` (`3 ≤ w ≤ 17`) is rotation
  equivalent to a tuple emitted by `tupJob` of some group of `allF0`.

Heavy lemmas are general in `N`; numerals only enter through T7a's prime-data lemmas.
-/

namespace VanishingSums.Search

/-- the full raw candidate list of one group: all set partitions, all of `cls` in every block. -/
def rawFull (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat)) (a : Nat)
    (f0 : List Nat) : List (List Nat) :=
  (setParts f0).flatMap fun blocks => prodCands (bmaxOf w p a)
    (blocks.map fun P => ecand N (N / 2) (NmOf N PR p) cls P (bmaxOf w p a))

/-- the claimed key set of a candidate in `tupJob`. -/
def keyFn (PR : List Nat) (N : Nat) (p a : Nat) (g : List Nat) : List (List Int) :=
  if 1 < a then properKeys (qsOf PR p) (NmOf N PR p) g else []

/-- `tupJob` of the unsplit job is `dfsH` over the candidates. -/
theorem tupJob_eq (N : Nat) (PR : List Nat) (w p a : Nat) (f0 : List Nat) (C : List (List Nat))
    (hf : f0Ok N PR p a f0 = true) (hC : C.length ≤ BIG) (hp : 0 < p - 1) :
    tupJob N PR w p a f0 C [] 0 BIG =
      dfsH N (N / p) a (reachTab (dedupS (isort (C.map List.length))) (w - a) (p - 1))
        (C.map fun g => (g, keyFn PR N p a g)) (p - 1) 1 (w - a) f0 (keyFn PR N p a f0) := by
  unfold tupJob
  rw [if_neg (by simp [hf])]
  exact dfsJob_full _ _ _ _ _ BIG (by simpa using hC) _ _ _ _ _ hp

end VanishingSums.Search

namespace VanishingSums

open Search

theorem NmOf_pos {p : ℕ} (hp : p ∈ PR17) (h3 : 3 ≤ p) : 0 < NmOf N17 PR17 p := by
  have h := N17_eq_NmOf_mul hp h3
  have hN : 0 < N17 := by unfold N17; norm_num
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at h; omega)

theorem msEq (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    {S T : List ℕ} (hS : ∀ x ∈ S, NmOf N17 PR17 p ∣ x) (hT : ∀ x ∈ T, NmOf N17 PR17 p ∣ x) :
    msVec (qsOf PR17 p) (NmOf N17 PR17 p) S = msVec (qsOf PR17 p) (NmOf N17 PR17 p) T ↔
      (ofExps ζ S).sum = (ofExps ζ T).sum := by
  have hprim : IsPrimitiveRoot ζ (NmOf N17 PR17 p * (qsOf PR17 p).prod) := by
    rw [← mpOf_eq_prod]
    have e := N17_eq_NmOf_mul hp h3
    rw [← e]; exact hζ
  have := msVec_eq_iff (qsOf PR17 p) qsOf_props.1 qsOf_props.2 _ (NmOf_pos hp h3) ζ hprim S T hS hT
  rw [this]
  simp [ofExps, Multiset.sum_coe]

theorem isZ_msVec_iff (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    {t : List ℕ} (ht : ∀ x ∈ t, NmOf N17 PR17 p ∣ x) :
    isZ (msVec (qsOf PR17 p) (NmOf N17 PR17 p) t) = true ↔ (ofExps ζ t).sum = 0 := by
  have h0 := msEq ζ hζ p hp h3 ht (T := []) (by simp)
  have e : (ofExps ζ []).sum = 0 := by simp [ofExps]
  rw [e] at h0
  rw [← h0, isZ_iff]
  have hm : msVec (qsOf PR17 p) (NmOf N17 PR17 p) [] = List.replicate (dimOf (qsOf PR17 p)) 0 := rfl
  rw [hm, List.eq_replicate_iff]
  have hl := msVec_length (qsOf PR17 p) (NmOf N17 PR17 p) t
  exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩

theorem hasVP_false (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    {S : List ℕ} (hS : ∀ x ∈ S, NmOf N17 PR17 p ∣ x)
    (h : ∀ t : List ℕ, List.Subperm t S → 0 < t.length → t.length < S.length → (ofExps ζ t).sum ≠ 0) :
    hasVP (qsOf PR17 p) (NmOf N17 PR17 p) S = false := by
  by_contra hne
  obtain ⟨t, ht, h1, h2, h3'⟩ := (hasVP_iff _ _ _).1 (by simpa using hne)
  exact h t ht h1 h2 ((isZ_msVec_iff ζ hζ p hp h3 (fun x hx => hS x (ht.subset hx))).1 h3')

theorem candOk_of (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    (a : ℕ) (f0 g : List ℕ) (hf0 : ∀ x ∈ f0, NmOf N17 PR17 p ∣ x)
    (hg : ∀ x ∈ g, x < N17 ∧ NmOf N17 PR17 p ∣ x) (ha : a ≤ g.length)
    (hval : (ofExps ζ g).sum = (ofExps ζ f0).sum)
    (hiig : ∀ t : List ℕ, List.Subperm t g → 0 < t.length → t.length < g.length → (ofExps ζ t).sum ≠ 0) :
    candOk N17 PR17 p a f0 g = true := by
  have hgd : ∀ x ∈ g, NmOf N17 PR17 p ∣ x := fun x hx => (hg x hx).2
  have hvp := hasVP_false ζ hζ p hp h3 hgd hiig
  simp only [candOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨fun x hx => (hg x hx).1, fun x hx => Nat.mod_eq_zero_of_dvd (hgd x hx)⟩, ha⟩,
    (msEq ζ hζ p hp h3 hgd hf0).2 hval⟩, hvp⟩

theorem f0Ok_of (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    (a : ℕ) (f0 : List ℕ) (hf0 : ∀ x ∈ f0, NmOf N17 PR17 p ∣ x) (hlen : f0.length = a)
    (hi : (ofExps ζ f0).sum ≠ 0)
    (hii0 : ∀ t : List ℕ, List.Subperm t f0 → 0 < t.length → t.length < f0.length →
      (ofExps ζ t).sum ≠ 0) :
    f0Ok N17 PR17 p a f0 = true := by
  have h1 : isZ (msVec (qsOf PR17 p) (NmOf N17 PR17 p) f0) = false := by
    by_contra hne
    exact hi ((isZ_msVec_iff ζ hζ p hp h3 hf0).1 (by simpa using hne))
  have h2 := hasVP_false ζ hζ p hp h3 hf0 hii0
  simp [f0Ok, h1, h2]

theorem mem_allF0 (w p a : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p) (hpw : p ≤ w) (ha : 1 ≤ a)
    (hpa : p * a ≤ w) (tail : List ℕ)
    (ht : tail ∈ cwr ((List.range (mpOf PR17 p)).map (NmOf N17 PR17 p * ·)) (a - 1))
    (hok : f0Ok N17 PR17 p a (isort (0 :: tail)) = true) :
    (p, a, isort (0 :: tail)) ∈ allF0 N17 PR17 w := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hlt : a' < w / p := by
    have : a' + 1 ≤ w / p := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hpa)
    omega
  unfold allF0
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_filterMap,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨p, ⟨hp, h3, hpw⟩, a', hlt, tail, by simpa using ht, ?_⟩
  simp [hok]

theorem sum_tail_fin (p : ℕ) (hp : 1 ≤ p) (f : Fin p → ℕ) :
    ∑ j : Fin p, f j = f ⟨0, by omega⟩ + ∑ i : Fin (p - 1), f ⟨i + 1, by have := i.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  rfl

theorem sum_ge_erase (p a : ℕ) (f : Fin p → ℕ) (hf : ∀ j, a ≤ f j) (j : Fin p) :
    f j + (p - 1) * a ≤ ∑ i, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
  have := Finset.card_nsmul_le_sum (Finset.univ.erase j) f a (fun i _ => hf i)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j)] at this
  simpa using Nat.add_le_add_left this (f j)

theorem sum_ge_card (p a : ℕ) (f : Fin p → ℕ) (hf : ∀ j, a ≤ f j) : p * a ≤ ∑ i, f i := by
  simpa using Finset.card_nsmul_le_sum Finset.univ f a (fun i _ => hf i)

theorem tupJob_complete (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (w : ℕ) (hw3 : 3 ≤ w) (hw : w ≤ 17)
    (Lp : List (Nat × List (List Nat))) (Cs : Nat → Nat → List Nat → List (List Nat))
    (hcls : ∀ p ∈ PR17, 3 ≤ p → p ≤ w → ∀ Y : Multiset ℂ, IsMinimalVanishing Y →
        Multiset.card Y + (p - 2) ≤ w → (∀ z ∈ Y, z ^ (N17 / NMOf N17 PR17 p) = 1) →
        ∃ S ∈ clsAt Lp p, 0 ∈ S ∧ (∀ x ∈ S, x < N17) ∧ RotEquiv (ofExps ζ S) Y)
    (hC : ∀ g0 ∈ allF0 N17 PR17 w,
        ∀ g ∈ rawFull N17 PR17 w g0.1 (clsAt Lp g0.1) g0.2.1 g0.2.2,
          candOk N17 PR17 g0.1 g0.2.1 g0.2.2 g = true → g ∈ Cs g0.1 g0.2.1 g0.2.2)
    (hBIG : ∀ g0 ∈ allF0 N17 PR17 w, (Cs g0.1 g0.2.1 g0.2.2).length ≤ BIG)
    (s : Multiset ℂ) (hs : IsMinimalVanishing s) (hsw : Multiset.card s = w) :
    ∃ g0 ∈ allF0 N17 PR17 w,
      ∃ h ∈ tupJob N17 PR17 w g0.1 g0.2.1 g0.2.2 (Cs g0.1 g0.2.1 g0.2.2) [] 0 BIG,
        RotEquiv (ofExps ζ h) s := by
  obtain ⟨p, hp3, hpR, hpc, F, hFd, h0F, hmin, hsl, hrot, hval, hi, hii, hno⟩ :=
    nf_exps ζ hζ s hs (by omega) (by omega)
  have hpw : p ≤ w := by omega
  have hFd' : ∀ j, ∀ x ∈ F j, x < N17 ∧ NmOf N17 PR17 p ∣ x := hFd
  obtain ⟨F0, hF0⟩ : ∃ F0, F ⟨0, by omega⟩ = F0 := ⟨_, rfl⟩
  rw [hF0] at h0F hmin hval hi
  have hFd0 : ∀ x ∈ F0, x < N17 ∧ NmOf N17 PR17 p ∣ x := by
    intro x hx; exact hFd' ⟨0, by omega⟩ x (by rw [hF0]; exact hx)
  have hii0F : ∀ t : List ℕ, List.Subperm t F0 → 0 < t.length → t.length < F0.length →
      (ofExps ζ t).sum ≠ 0 := by
    intro t ht h1 h2
    exact hii ⟨0, by omega⟩ t (by rw [hF0]; exact ht) h1 (by rw [hF0]; exact h2)
  have ha1 : 1 ≤ F0.length := List.length_pos_of_mem h0F
  obtain ⟨a, ha⟩ : ∃ a, F0.length = a := ⟨_, rfl⟩
  rw [ha] at ha1
  have hamin : ∀ k, a ≤ (F k).length := fun k => ha ▸ hmin k
  have hpa : p * a ≤ w := by
    have := sum_ge_card p a (fun j => (F j).length) hamin
    omega
  -- the group
  obtain ⟨tail, htail⟩ : ∃ tail, tail = isort (F0.erase 0) := ⟨_, rfl⟩
  obtain ⟨f0, hf0d⟩ : ∃ f0, f0 = isort (0 :: tail) := ⟨_, rfl⟩
  have hperm : f0.Perm F0 := by
    rw [hf0d]
    refine (isort_perm _).trans ?_
    rw [htail]
    exact (List.Perm.cons 0 (isort_perm _)).trans (List.perm_cons_erase h0F).symm
  have hf0len : f0.length = a := by rw [hperm.length_eq, ha]
  have hf0d' : ∀ x ∈ f0, x < N17 ∧ NmOf N17 PR17 p ∣ x :=
    fun x hx => hFd0 x (hperm.mem_iff.1 hx)
  have hf0N : ∀ x ∈ f0, NmOf N17 PR17 p ∣ x := fun x hx => (hf0d' x hx).2
  have hsum0 : (ofExps ζ f0).sum = (ofExps ζ F0).sum := by rw [ofExps_perm ζ hperm]
  have hi0 : (ofExps ζ f0).sum ≠ 0 := by rw [hsum0]; exact hi
  have hii0 : ∀ t : List ℕ, List.Subperm t f0 → 0 < t.length → t.length < f0.length →
      (ofExps ζ t).sum ≠ 0 := fun t ht h1 h2 =>
    hii0F t (ht.trans hperm.subperm) h1 (by rw [← hperm.length_eq]; exact h2)
  have hf0ok := f0Ok_of ζ hζ p hpR hp3 a f0 hf0N hf0len hi0 hii0
  have hsortedElts : ((List.range (mpOf PR17 p)).map (NmOf N17 PR17 p * ·)).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (List.pairwise_lt_range.imp (fun h => Nat.mul_le_mul_left _ h.le))
  have htailc : tail ∈ cwr ((List.range (mpOf PR17 p)).map (NmOf N17 PR17 p * ·)) (a - 1) := by
    rw [mem_cwr _ _ hsortedElts]
    refine ⟨?_, ?_, ?_⟩
    · rw [htail, (isort_perm _).length_eq, List.length_erase_of_mem h0F, ha]
    · rw [htail]; exact isort_pairwise _
    · intro x hx
      rw [htail, mem_isort] at hx
      obtain ⟨hlt, k, hk⟩ := hFd0 x (List.mem_of_mem_erase hx)
      simp only [List.mem_map, List.mem_range]
      refine ⟨k, ?_, hk.symm⟩
      have e := N17_eq_NmOf_mul hpR hp3
      by_contra hge
      have h' : NmOf N17 PR17 p * mpOf PR17 p ≤ NmOf N17 PR17 p * k :=
        Nat.mul_le_mul_left _ (not_lt.1 hge)
      omega
  have hg0 : (p, a, f0) ∈ allF0 N17 PR17 w := by
    rw [hf0d]
    exact mem_allF0 w p a hpR hp3 hpw ha1 hpa tail htailc (by rw [← hf0d]; exact hf0ok)
  have hBIG' : (Cs p a f0).length ≤ BIG := hBIG _ hg0
  have hjlt : ∀ i : Fin (p - 1), i.val + 1 < p := fun i => by have := i.isLt; omega
  -- candidates for each piece
  have hex : ∀ i : Fin (p - 1), ∃ g ∈ Cs p a f0, g.Perm (F ⟨i + 1, hjlt i⟩) := by
    intro i
    have hgb : (F ⟨i + 1, hjlt i⟩).length ≤ bmaxOf w p a := by
      have : (F ⟨i + 1, hjlt i⟩).length + (p - 1) * a ≤ ∑ j : Fin p, (F j).length :=
        sum_ge_erase p a (fun j => (F j).length) hamin ⟨i + 1, hjlt i⟩
      unfold bmaxOf
      omega
    obtain ⟨g', hg'mem, hg'perm⟩ := cand_raw ζ hζ p hpR hp3 w (bmaxOf w p a) (clsAt Lp p)
      (hcls p hpR hp3 hpw) f0 (F ⟨i + 1, hjlt i⟩) (by rw [hf0d]; exact isort_pairwise _) hf0d'
      (hFd' _) (by rw [hval _, hsum0]) hi0 hii0
      (fun t ht h1 h2 => hii _ t ht h1 h2) hgb
      (by rw [hf0len]; exact window_le w p a hp3 ha1 hpa)
    have hg'N : ∀ x ∈ g', x < N17 ∧ NmOf N17 PR17 p ∣ x :=
      fun x hx => hFd' _ x (hg'perm.mem_iff.1 hx)
    have hcand : candOk N17 PR17 p a f0 g' = true :=
      candOk_of ζ hζ p hpR hp3 a f0 g' hf0N hg'N
        (by rw [hg'perm.length_eq]; exact hamin _)
        (by rw [ofExps_perm ζ hg'perm, hval _, hsum0])
        (fun t ht h1 h2 => hii _ t (ht.trans hg'perm.subperm) h1 (by rw [← hg'perm.length_eq]; exact h2))
    exact ⟨g', hC (p, a, f0) hg0 g' hg'mem hcand, hg'perm⟩
  choose G hGmem hGperm using hex
  obtain ⟨gs, hgsd⟩ : ∃ gs, gs = List.ofFn G := ⟨_, rfl⟩
  have hgslen : gs.length = p - 1 := by rw [hgsd]; simp
  have hgsmem : ∀ g ∈ gs, g ∈ Cs p a f0 := by
    intro g hg
    rw [hgsd] at hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
    exact hGmem i
  have hgsget : ∀ i (hi : i < gs.length), gs.get ⟨i, hi⟩ = G ⟨i, by omega⟩ := by
    intro i hi; subst hgsd; simp
  have hgsperm : ∀ i (hi : i < gs.length),
      (gs.get ⟨i, hi⟩).Perm (F ⟨i + 1, by omega⟩) := by
    intro i hi
    rw [hgsget]
    exact hGperm ⟨i, by omega⟩
  have hgssum : (gs.map List.length).sum = w - a := by
    have h1 : (gs.map List.length).sum = ∑ i : Fin (p - 1), (F ⟨i + 1, hjlt i⟩).length := by
      rw [hgsd, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl (fun i _ => (hGperm i).length_eq)
    have h2 : ∑ j : Fin p, (F j).length = (F ⟨0, by omega⟩).length +
        ∑ i : Fin (p - 1), (F ⟨i + 1, hjlt i⟩).length :=
      sum_tail_fin p (by omega) (fun j => (F j).length)
    rw [hsl] at h2
    rw [hF0, ha] at h2
    omega
  -- the tuple
  refine ⟨(p, a, f0), hg0, f0 ++ tupleH N17 (N17 / p) 1 gs, ?_, ?_⟩
  · show _ ∈ tupJob N17 PR17 w p a f0 (Cs p a f0) [] 0 BIG
    rw [tupJob_eq N17 PR17 w p a f0 (Cs p a f0) hf0ok hBIG' (by omega)]
    have key := dfsH_complete N17 (N17 / p) a
      (reachTab (dedupS (isort ((Cs p a f0).map List.length))) (w - a) (p - 1))
      ((Cs p a f0).map fun g => (g, keyFn PR17 N17 p a g))
      (gs.map fun g => (g, keyFn PR17 N17 p a g)) 1 f0 (keyFn PR17 N17 p a f0)
      (by
        intro gk hgk
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hgk
        exact List.mem_map.2 ⟨g, hgsmem g hg, rfl⟩)
      (by
        intro k hk
        have hxl : ((gs.map fun g => (g, keyFn PR17 N17 p a g)).drop (k + 1)).map
            (·.1.length) = (gs.map List.length).drop (k + 1) := by
          rw [List.map_drop, List.map_map]; rfl
        rw [hxl]
        have hk' : k < gs.length := by simpa using hk
        have := mem_reachTab (dedupS (isort ((Cs p a f0).map List.length))) (w - a) (p - 1)
          ((gs.map List.length).drop (k + 1))
          (by rw [List.length_drop, List.length_map]; omega)
          (by
            intro x hx
            obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop hx)
            rw [mem_dedupS, mem_isort]
            exact List.mem_map.2 ⟨g, hgsmem g hg, rfl⟩)
          (by
            have := List.sum_take_add_sum_drop (gs.map List.length) (k + 1)
            omega)
        rw [List.length_drop, List.length_map] at this
        simpa [hxl] using this)
      (by
        by_cases h1a : a = 1
        · simp [h1a]
        · have h1a' : 1 < a := by omega
          have hkf : ∀ g, keyFn PR17 N17 p a g
              = properKeys (qsOf PR17 p) (NmOf N17 PR17 p) g := fun g => if_pos h1a'
          have hmapk : (gs.map fun g => (g, keyFn PR17 N17 p a g)).map (·.2)
              = gs.map (properKeys (qsOf PR17 p) (NmOf N17 PR17 p)) := by
            rw [List.map_map]; simp only [Function.comp_def, hkf]
          rw [hmapk, hkf f0, interAll_nil _ _ f0 gs ?_]
          · simp
          · intro r hr hgs
            obtain ⟨t0, ht0, h01, h02, rfl⟩ := (properKeys_spec _ _ _ _).1 hr
            apply hno
            refine ⟨(ofExps ζ t0).sum, fun j => ?_⟩
            have ht0N : ∀ x ∈ t0, NmOf N17 PR17 p ∣ x := fun x hx => hf0N x (ht0.subset hx)
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
            · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hj, hF0]
              exact ⟨t0, ht0.trans hperm.subperm, h01, by rw [← hperm.length_eq]; exact h02, rfl⟩
            · let i : Fin (p - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
              have hj : j = ⟨i.val + 1, hjlt i⟩ := Fin.ext (by simp [i]; omega)
              have hmem : G i ∈ gs := by
                rw [hgsd]; exact List.mem_ofFn.2 ⟨i, rfl⟩
              obtain ⟨t, ht, h1, h2, heq⟩ := (properKeys_spec _ _ _ _).1 (hgs _ hmem)
              have htN : ∀ x ∈ t, NmOf N17 PR17 p ∣ x := fun x hx =>
                (hFd' _ x ((hGperm i).mem_iff.1 (ht.subset hx))).2
              rw [hj]
              exact ⟨t, ht.trans (hGperm i).subperm, h1, by rw [← (hGperm i).length_eq]; exact h2,
                ((msEq ζ hζ p hpR hp3 ht0N htN).1 heq).symm⟩)
    have e1 : (gs.map fun g => (g, keyFn PR17 N17 p a g)).length = p - 1 := by simpa using hgslen
    have e2 : ((gs.map fun g => (g, keyFn PR17 N17 p a g)).map (·.1.length)).sum = w - a := by
      rw [List.map_map]; exact hgssum
    have e3 : (gs.map fun g => (g, keyFn PR17 N17 p a g)).map (·.1) = gs := by
      rw [List.map_map]
      first | exact List.map_id _ | exact (List.map_congr_left (fun _ _ => rfl)).trans (List.map_id _)
    rw [e1, e2, e3] at key
    exact key
  · have hFlt : ∀ j, ∀ x ∈ F j, x < N17 := fun j x hx => (hFd' j x hx).1
    have hcd := ofExps_tupleH ζ hζ p hpR hp3 F hFlt gs hgslen hgsperm
    rw [hF0] at hcd
    have : ofExps ζ (f0 ++ tupleH N17 (N17 / p) 1 gs) =
        cdkSum p (ζ ^ (N17 / p)) (fun j => ofExps ζ (F j)) := by
      rw [← hcd]; exact ofExps_perm ζ (hperm.append_right _)
    show RotEquiv (ofExps ζ (f0 ++ tupleH N17 (N17 / p) 1 gs)) s
    rw [this]; exact hrot

#print axioms tupJob_complete
#print axioms candOk_of
#print axioms f0Ok_of
#print axioms mem_allF0

end VanishingSums
