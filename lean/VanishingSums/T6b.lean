import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T3
import VanishingSums.T6
import VanishingSums.T7a

/-!
# M4, item T6b: completeness of `dfsH`, `reachTab`, and the split tree
(`research/vanishing-sums/t7-strategy.md` Section 5.3, `m4-design.md` Section 3 row T6b)

* `tupleH`, `interAll`, `mem_reachTab`, `interAll_nil`, `ofExps_tupleH`;
* `dfsH_complete`, `dfsJob_full` (the unsplit job is `dfsH`);
* the split tree: for a well-formed `Split`, a tuple is in the unsplit job `tupJob ... [] 0 BIG`
  iff it is in a job of `Split.jobs` (`tupJob_split_iff`, `tupJob_cover`, `tupJob_jobs_sub`).
  Hypothesis: the candidate list has length at most `BIG`.
-/

namespace VanishingSums.Search

open VanishingSums

/-! ## `tupleH`, `interAll` -/

/-- the concatenation `dfsH` builds: block `i` shifted by `(j + i) * shift`. -/
def tupleH (N shift : ℕ) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | j, g :: gs => g.map (fun x => (x + j * shift) % N) ++ tupleH N shift (j + 1) gs

def interAll : List (List Int) → List (List (List Int)) → List (List Int)
  | inter, [] => inter
  | inter, k :: ks => interAll (inter.filter fun r => k.contains r) ks

theorem mem_interAll : ∀ (ks : List (List (List Int))) (inter : List (List Int)) (r : List Int),
    r ∈ interAll inter ks ↔ r ∈ inter ∧ ∀ k ∈ ks, r ∈ k
  | [], inter, r => by simp [interAll]
  | k :: ks, inter, r => by
    rw [interAll, mem_interAll ks]
    simp only [List.mem_filter, List.contains_iff_mem, List.mem_cons, forall_eq_or_imp]
    tauto

/-- `interAll` of the proper-subsum value sets is empty when no value lies in all of them. -/
theorem interAll_nil (qs : List ℕ) (Nm : ℕ) (f0 : List ℕ) (gs : List (List ℕ))
    (hval : ∀ r, r ∈ properKeys qs Nm f0 → (∀ g ∈ gs, r ∈ properKeys qs Nm g) → False) :
    interAll (properKeys qs Nm f0) (gs.map (properKeys qs Nm)) = [] := by
  cases hx : interAll (properKeys qs Nm f0) (gs.map (properKeys qs Nm)) with
  | nil => rfl
  | cons r t =>
    exfalso
    have hr : r ∈ interAll (properKeys qs Nm f0) (gs.map (properKeys qs Nm)) := by
      rw [hx]; simp
    rw [mem_interAll] at hr
    exact hval r hr.1 fun g hg => hr.2 _ (List.mem_map_of_mem hg)

/-! ## `reachTab` -/

def rr (ws : List ℕ) (target : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => reachStep ws target (rr ws target k)

theorem reachTab_succ (ws : List ℕ) (t n : ℕ) :
    reachTab ws t (n + 1) =
      reachTab ws t n ++ [reachStep ws t ((reachTab ws t n).getLastD [0])] := by
  simp [reachTab, List.range_succ, List.foldl_append]

theorem reachTab_spec (ws : List ℕ) (t : ℕ) : ∀ n : ℕ,
    (reachTab ws t n).length = n + 1 ∧ ∀ k ≤ n, (reachTab ws t n).getD k [] = rr ws t k
  | 0 => by
    refine ⟨by simp [reachTab], fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [reachTab, rr]
  | n + 1 => by
    obtain ⟨hlen, hget⟩ := reachTab_spec ws t n
    have hlast : (reachTab ws t n).getLastD [0] = rr ws t n := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen]
      have := hget n le_rfl
      have hn : n < (reachTab ws t n).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn] at this
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hn]
      simpa using this
    rw [reachTab_succ, hlast]
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    by_cases hkn : k ≤ n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]
      exact hget k hkn
    · obtain rfl : k = n + 1 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      simp [rr]

theorem mem_rr (ws : List ℕ) (target : ℕ) : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ ws) →
    xs.sum ≤ target → xs.sum ∈ rr ws target xs.length := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _ _; simp [rr]
  | append_singleton xs x ih =>
    intro hx hsum
    simp only [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton] at hsum ⊢
    have h1 := ih (fun y hy => hx y (List.mem_append_left _ hy)) (by omega)
    have h2 : x ∈ ws := hx x (by simp)
    show xs.sum + x ∈ reachStep ws target (rr ws target xs.length)
    unfold reachStep
    rw [mem_dedupS, mem_isort, List.mem_flatMap]
    exact ⟨xs.sum, h1, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨h2, by simpa using hsum⟩, rfl⟩⟩

theorem mem_reachTab (ws : List ℕ) (target n : ℕ) (xs : List ℕ) (hk : xs.length ≤ n)
    (hx : ∀ x ∈ xs, x ∈ ws) (hsum : xs.sum ≤ target) :
    xs.sum ∈ (reachTab ws target n).getD xs.length [] := by
  rw [(reachTab_spec ws target n).2 _ hk]
  exact mem_rr ws target xs hx hsum

/-! ## `dfsH_complete` -/

theorem dfsH_complete (N shift a : ℕ) (reach : List (List ℕ))
    (cs : List (List ℕ × List (List Int))) :
    ∀ (gs : List (List ℕ × List (List Int))) (j : ℕ) (h : List ℕ) (inter : List (List Int)),
      (∀ gk ∈ gs, gk ∈ cs) →
      (∀ k < gs.length,
        ((gs.drop (k + 1)).map (·.1.length)).sum ∈ reach.getD (gs.length - (k + 1)) []) →
      (a == 1 || (interAll inter (gs.map (·.2))).isEmpty) = true →
      h ++ tupleH N shift j (gs.map (·.1)) ∈
        dfsH N shift a reach cs gs.length j ((gs.map (·.1.length)).sum) h inter
  | [], j, h, inter, _, _, hl => by
    simp only [List.map_nil, List.length_nil, List.sum_nil, interAll] at hl ⊢
    simp [tupleH, dfsH, hl]
  | gk :: gs, j, h, inter, hcs, hreach, hl => by
    have hgk : gk ∈ cs := hcs gk (by simp)
    have h0 := hreach 0 (by simp)
    simp only [List.length_cons, List.drop_succ_cons, List.drop_zero, Nat.zero_add,
      Nat.add_sub_cancel] at h0
    have ih := dfsH_complete N shift a reach cs gs (j + 1)
      (h ++ gk.1.map fun x => (x + j * shift) % N)
      (if a == 1 then inter else inter.filter fun r => gk.2.contains r)
      (fun g hg => hcs g (by simp [hg]))
      (fun k hk => by
        have := hreach (k + 1) (by simpa using hk)
        simpa [Nat.add_sub_add_right] using this)
      (by
        simp only [interAll, List.map_cons] at hl
        by_cases ha : a == 1
        · simp [ha]
        · simp only [ha, ↓reduceIte]
          simpa [ha] using hl)
    simp only [List.map_cons, List.length_cons, List.sum_cons, tupleH, dfsH,
      List.mem_flatMap]
    refine ⟨gk, hgk, ?_⟩
    have hb : gk.1.length ≤ gk.1.length + (gs.map (·.1.length)).sum := by omega
    have hr : gk.1.length + (gs.map (·.1.length)).sum - gk.1.length = (gs.map (·.1.length)).sum := by omega
    have hg : (decide (gk.1.length ≤ gk.1.length + (gs.map (·.1.length)).sum) &&
        (reach.getD gs.length []).contains (gs.map (·.1.length)).sum) = true := by
      rw [List.contains_iff_mem.2 h0]; simp
    simp only [hr]
    rw [if_pos hg]
    simpa [List.append_assoc] using ih

/-! ## `dfsJob` -/

theorem dfsJob_full_aux (N shift a : ℕ) (reach : List (List ℕ))
    (cs : List (List ℕ × List (List Int))) (hi : ℕ) (hcs : cs.length ≤ hi)
    (left j rem : ℕ) (h : List ℕ) (inter : List (List Int)) :
    dfsJob N shift a reach cs [] 0 hi left j rem h inter = dfsH N shift a reach cs left j rem h inter := by
  cases left with
  | zero => simp [dfsJob]
  | succ left =>
    simp only [dfsJob, dfsH, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le hcs]

/-- the unsplit job is the full search. -/
theorem dfsJob_full (N shift a : ℕ) (reach : List (List ℕ)) (cs : List (List ℕ × List (List Int)))
    (hi : ℕ) (hcs : cs.length ≤ hi) (left j rem : ℕ) (h : List ℕ) (inter : List (List Int))
    (_hleft : 0 < left) :
    dfsJob N shift a reach cs [] 0 hi left j rem h inter = dfsH N shift a reach cs left j rem h inter :=
  dfsJob_full_aux N shift a reach cs hi hcs left j rem h inter

/-! ## Splitting a range, fixing an index -/

theorem dfsJob_union (N shift a : ℕ) (reach : List (List ℕ))
    (cs : List (List ℕ × List (List Int))) (lo c hi : ℕ) (hlc : lo ≤ c) (hch : c ≤ hi) :
    ∀ (pre : List ℕ) (left j rem : ℕ) (h : List ℕ) (inter : List (List Int)),
      pre.length < left → ∀ x,
      x ∈ dfsJob N shift a reach cs pre lo hi left j rem h inter ↔
        x ∈ dfsJob N shift a reach cs pre lo c left j rem h inter ∨
        x ∈ dfsJob N shift a reach cs pre c hi left j rem h inter
  | [], left, j, rem, h, inter, hl, x => by
    cases left with
    | zero => simp at hl
    | succ left =>
      have hsplit : (cs.drop lo).take (hi - lo) =
          (cs.drop lo).take (c - lo) ++ (cs.drop c).take (hi - c) := by
        have : hi - lo = (c - lo) + (hi - c) := by omega
        rw [this, List.take_add, List.drop_drop]
        congr 3
        omega
      simp only [dfsJob, hsplit, List.flatMap_append, List.mem_append]
  | i :: pre, left, j, rem, h, inter, hl, x => by
    cases left with
    | zero => simp at hl
    | succ left =>
      have hl' : pre.length < left := by simpa using hl
      simp only [dfsJob]
      rcases hcs : cs[i]? with _ | gk
      · simp
      · simp only
        by_cases hg : (gk.1.length ≤ rem && (reach.getD left []).contains (rem - gk.1.length)) = true
        · simp only [hg, ite_true]
          exact dfsJob_union N shift a reach cs lo c hi hlc hch pre left (j + 1) _ _ _ hl' x
        · simp only [hg, ite_false]
          simp

theorem dfsJob_one (N shift a : ℕ) (reach : List (List ℕ))
    (cs : List (List ℕ × List (List Int))) (hi lo : ℕ) (hcs : cs.length ≤ hi) :
    ∀ (pre : List ℕ) (left j rem : ℕ) (h : List ℕ) (inter : List (List Int)),
      pre.length + 1 < left → ∀ x,
      x ∈ dfsJob N shift a reach cs pre lo (lo + 1) left j rem h inter ↔
        x ∈ dfsJob N shift a reach cs (pre ++ [lo]) 0 hi left j rem h inter
  | [], left, j, rem, h, inter, hl, x => by
    obtain ⟨l2, rfl⟩ : ∃ l2, left = l2 + 2 := ⟨left - 2, by simp at hl; omega⟩
    simp only [List.nil_append]
    simp only [dfsJob]
    rcases hcs' : cs[lo]? with _ | gk
    · have : cs.drop lo = [] := List.drop_eq_nil_of_le (by
        simpa using List.getElem?_eq_none_iff.1 hcs')
      simp [this]
    · have hlt : lo < cs.length := (List.getElem?_eq_some_iff.1 hcs').1
      have hgk : cs[lo] = gk := (List.getElem?_eq_some_iff.1 hcs').2
      have hd : (cs.drop lo).take (lo + 1 - lo) = [gk] := by
        rw [List.drop_eq_getElem_cons hlt, hgk]
        simp
      rw [hd]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hg : (gk.1.length ≤ rem && (reach.getD (l2 + 1) []).contains (rem - gk.1.length)) = true
      · simp only [hg, ite_true]
        simp only [dfsH, List.drop_zero, Nat.sub_zero, List.take_of_length_le hcs]
      · simp only [if_neg hg, List.not_mem_nil]
  | i :: pre, left, j, rem, h, inter, hl, x => by
    obtain ⟨l1, rfl⟩ : ∃ l1, left = l1 + 1 := ⟨left - 1, by simp at hl; omega⟩
    have hl' : pre.length + 1 < l1 := by simpa using hl
    simp only [List.cons_append, dfsJob]
    rcases hcs' : cs[i]? with _ | gk
    · simp
    · simp only
      by_cases hg : (gk.1.length ≤ rem && (reach.getD l1 []).contains (rem - gk.1.length)) = true
      · simp only [hg, ite_true]
        exact dfsJob_one N shift a reach cs hi lo hcs pre l1 (j + 1) _ _ _ hl' x
      · simp only [if_neg hg, List.not_mem_nil]

/-! ## The split tree -/

section Split

/-- the tuples of the range `[lo, hi)` after the fixed indices `pre`. -/
abbrev DJ (N shift a : ℕ) (reach : List (List ℕ)) (cs : List (List ℕ × List (List Int)))
    (L j rem : ℕ) (h : List ℕ) (inter : List (List Int)) (pre : List ℕ) (lo hi : ℕ) :
    List (List ℕ) :=
  dfsJob N shift a reach cs pre lo hi L j rem h inter

variable {N shift a : ℕ} {reach : List (List ℕ)} {cs : List (List ℕ × List (List Int))}
  {L j rem : ℕ} {h : List ℕ} {inter : List (List Int)}

mutual
theorem jobs_iff (hcs : cs.length ≤ BIG) (maxLvl : ℕ) (hL : maxLvl ≤ L) :
    ∀ (s : Split) (lvl : ℕ) (pre : List ℕ) (lo hi : ℕ), s.wf maxLvl lvl lo hi = true →
      pre.length + 1 = lvl → ∀ x,
      x ∈ DJ N shift a reach cs L j rem h inter pre lo hi ↔
        ∃ job ∈ s.jobs pre lo hi,
          x ∈ DJ N shift a reach cs L j rem h inter job.1 job.2.1 job.2.2
  | .job, lvl, pre, lo, hi, _, _, x => by simp [Split.jobs]
  | .node cuts kids, lvl, pre, lo, hi, hwf, hpre, x => by
    by_cases hone : hi = lo + 1
    · simp only [Split.wf, hone, beq_self_eq_true, Bool.true_or, Bool.true_and, ite_true,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hwf
      obtain ⟨hlvl, hlen, hcut, hkids⟩ := hwf
      rw [Split.jobs]
      simp only [hone, beq_self_eq_true, ite_true]
      rw [dfsJob_one N shift a reach cs BIG lo hcs pre L j rem h inter (by omega) x]
      exact jobsL_iff hcs maxLvl hL kids cuts (lvl + 1) (pre ++ [lo]) 0 BIG hlen hcut hkids
        (by simp; omega) (by simp; omega) x
    · have hne : (hi == lo + 1) = false := by simpa using hone
      simp only [Split.wf, hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.false_eq_true, ite_false, ite_false, and_assoc] at hwf
      obtain ⟨hlvl1, hlo, hhi, hlvl, hlen, hcut, hkids⟩ := hwf
      rw [Split.jobs]
      simp only [hne, Bool.false_eq_true, ite_false, ite_false]
      exact jobsL_iff hcs maxLvl hL kids cuts lvl pre lo hi hlen hcut hkids hpre
        (by omega) x

theorem jobsL_iff (hcs : cs.length ≤ BIG) (maxLvl : ℕ) (hL : maxLvl ≤ L) :
    ∀ (kids : List Split) (cuts : List ℕ) (lvl : ℕ) (pre : List ℕ) (lo hi : ℕ),
      kids.length = cuts.length + 1 → cutsOk lo hi cuts = true →
      Split.wfL maxLvl lvl lo hi cuts kids = true → pre.length + 1 = lvl → pre.length < L →
      ∀ x, x ∈ DJ N shift a reach cs L j rem h inter pre lo hi ↔
        ∃ job ∈ Split.jobsL pre lo hi cuts kids,
          x ∈ DJ N shift a reach cs L j rem h inter job.1 job.2.1 job.2.2
  | [], cuts, lvl, pre, lo, hi, hlen, _, _, _, _, x => by simp at hlen
  | k :: ks, [], lvl, pre, lo, hi, hlen, _, hwf, hpre, hL', x => by
    simp only [Split.wfL] at hwf
    simp only [Split.jobsL]
    exact jobs_iff hcs maxLvl hL k lvl pre lo hi hwf hpre x
  | k :: ks, c :: cs', lvl, pre, lo, hi, hlen, hcut, hwf, hpre, hL', x => by
    simp only [cutsOk, Bool.and_eq_true, decide_eq_true_eq] at hcut
    obtain ⟨⟨hlc, hch⟩, hcut'⟩ := hcut
    simp only [Split.wfL, Bool.and_eq_true] at hwf
    obtain ⟨hk, hks⟩ := hwf
    have hlen' : ks.length = cs'.length + 1 := by simpa using hlen
    simp only [Split.jobsL]
    rw [dfsJob_union N shift a reach cs lo c hi hlc.le hch.le pre L j rem h inter hL' x,
      jobs_iff hcs maxLvl hL k lvl pre lo c hk hpre x,
      jobsL_iff hcs maxLvl hL ks cs' lvl pre c hi hlen' hcut' hks hpre hL' x]
    simp only [List.mem_append, or_and_right, exists_or]
end

end Split

/-- A well-formed split tree is a partition of the unsplit job: a tuple is in `tupJob ... [] 0 BIG`
iff it is in the `tupJob` of some job of `Split.jobs`. Hypothesis: `C.length ≤ BIG`. -/
theorem tupJob_split_iff (N : ℕ) (PR : List ℕ) (w p a : ℕ) (f0 : List ℕ) (C : List (List ℕ))
    (hC : C.length ≤ BIG) (s : Split) (hwf : s.wf (p - 1) 1 0 BIG = true) (h : List ℕ) :
    h ∈ tupJob N PR w p a f0 C [] 0 BIG ↔
      ∃ job ∈ s.jobs [] 0 BIG, h ∈ tupJob N PR w p a f0 C job.1 job.2.1 job.2.2 := by
  by_cases hf : f0Ok N PR p a f0 = true
  · simp only [tupJob, hf, Bool.not_true, Bool.false_eq_true, ite_false, ite_false]
    exact jobs_iff (by simpa using hC) (p - 1) le_rfl s 1 [] 0 BIG hwf rfl h
  · have hf' : f0Ok N PR p a f0 = false := by simpa using hf
    simp [tupJob, hf']

/-- Every tuple of the unsplit job is in some job of the split tree. -/
theorem tupJob_cover (N : ℕ) (PR : List ℕ) (w p a : ℕ) (f0 : List ℕ) (C : List (List ℕ))
    (hC : C.length ≤ BIG) (s : Split) (hwf : s.wf (p - 1) 1 0 BIG = true) (h : List ℕ)
    (hh : h ∈ tupJob N PR w p a f0 C [] 0 BIG) :
    ∃ job ∈ s.jobs [] 0 BIG, h ∈ tupJob N PR w p a f0 C job.1 job.2.1 job.2.2 :=
  (tupJob_split_iff N PR w p a f0 C hC s hwf h).1 hh

/-- Every tuple of a job of the split tree is in the unsplit job. -/
theorem tupJob_jobs_sub (N : ℕ) (PR : List ℕ) (w p a : ℕ) (f0 : List ℕ) (C : List (List ℕ))
    (hC : C.length ≤ BIG) (s : Split) (hwf : s.wf (p - 1) 1 0 BIG = true)
    (job : List ℕ × ℕ × ℕ) (hj : job ∈ s.jobs [] 0 BIG) (h : List ℕ)
    (hh : h ∈ tupJob N PR w p a f0 C job.1 job.2.1 job.2.2) :
    h ∈ tupJob N PR w p a f0 C [] 0 BIG :=
  (tupJob_split_iff N PR w p a f0 C hC s hwf h).2 ⟨job, hj, hh⟩

/-! ## `ofExps_tupleH` -/

theorem pow_mod_prim {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (n : ℕ) :
    ζ ^ (n % N) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem ofExps_append (ζ : ℂ) (l l' : List ℕ) : ofExps ζ (l ++ l') = ofExps ζ l + ofExps ζ l' := by
  unfold ofExps
  rw [List.map_append, ← Multiset.coe_add]

theorem ofExps_block {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (shift j : ℕ) {g g' : List ℕ}
    (hp : g.Perm g') :
    ofExps ζ (g.map fun x => (x + j * shift) % N) =
      (ofExps ζ g').map (fun z => (ζ ^ shift) ^ j * z) := by
  rw [ofExps_perm ζ (hp.map _)]
  unfold ofExps
  simp only [Multiset.map_coe, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, pow_mod_prim hζ, pow_add, ← pow_mul]
  rw [mul_comm j shift, mul_comm]

theorem ofExps_tupleH_aux {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (shift : ℕ) :
    ∀ (gs : List (List ℕ)) (j : ℕ) (H : ℕ → List ℕ),
      (∀ i (hi : i < gs.length), (gs.get ⟨i, hi⟩).Perm (H (j + i))) →
      ofExps ζ (tupleH N shift j gs) =
        ∑ i ∈ Finset.range gs.length,
          (ofExps ζ (H (j + i))).map (fun z => (ζ ^ shift) ^ (j + i) * z)
  | [], j, H, _ => by simp [tupleH, ofExps]
  | g :: gs, j, H, hperm => by
    rw [tupleH, ofExps_append, List.length_cons, Finset.sum_range_succ',
      ofExps_tupleH_aux hζ shift gs (j + 1) H (fun i hi => by
        have := hperm (i + 1) (by simpa using hi)
        simpa [show j + (i + 1) = j + 1 + i by omega] using this)]
    have h0 := hperm 0 (by simp)
    simp only [List.get_eq_getElem, List.getElem_cons_zero, Nat.add_zero] at h0
    rw [ofExps_block hζ shift j h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show j + (i + 1) = j + 1 + i by omega]

theorem ofExps_tupleH_gen {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (shift q : ℕ)
    (F : Fin (q + 1) → List ℕ) (gs : List (List ℕ)) (hlen : gs.length = q)
    (hperm : ∀ i (hi : i < gs.length), (gs.get ⟨i, hi⟩).Perm (F ⟨i + 1, by omega⟩)) :
    ofExps ζ (F ⟨0, by omega⟩ ++ tupleH N shift 1 gs) =
      cdkSum (q + 1) (ζ ^ shift) (fun j => ofExps ζ (F j)) := by
  let H : ℕ → List ℕ := fun i => if hi : i < q + 1 then F ⟨i, hi⟩ else []
  have hH : ∀ i (hi : i < q + 1), H i = F ⟨i, hi⟩ := fun i hi => by simp only [H]; rw [dif_pos hi]
  rw [ofExps_append, ofExps_tupleH_aux hζ shift gs 1 H (fun i hi => by
    rw [hH (1 + i) (by omega)]
    have := hperm i hi
    simpa [Nat.add_comm] using this), hlen]
  unfold cdkSum
  have e : ∀ j : Fin (q + 1), (ofExps ζ (F j)).map (fun x => (ζ ^ shift) ^ (j : ℕ) * x) =
      (ofExps ζ (H j)).map (fun x => (ζ ^ shift) ^ (j : ℕ) * x) := fun j => by
    rw [hH j j.2]
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ofExps ζ (H i)).map (fun x => (ζ ^ shift) ^ i * x)),
    Finset.sum_range_succ', add_comm]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm 1 i])
  · simp [hH 0 (by omega)]

theorem ofExps_tupleH (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    (F : Fin p → List ℕ) (hF : ∀ j, ∀ x ∈ F j, x < N17) (gs : List (List ℕ))
    (hlen : gs.length = p - 1)
    (hperm : ∀ i (hi : i < gs.length), (gs.get ⟨i, hi⟩).Perm (F ⟨i + 1, by omega⟩)) :
    ofExps ζ (F ⟨0, by omega⟩ ++ tupleH N17 (N17 / p) 1 gs)
      = cdkSum p (ζ ^ (N17 / p)) (fun j => ofExps ζ (F j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  exact ofExps_tupleH_gen hζ (N17 / (q + 1)) q F gs (by simpa using hlen) hperm

end VanishingSums.Search

#print axioms VanishingSums.Search.mem_reachTab
#print axioms VanishingSums.Search.dfsH_complete
#print axioms VanishingSums.Search.dfsJob_full
#print axioms VanishingSums.Search.interAll_nil
#print axioms VanishingSums.Search.ofExps_tupleH
#print axioms VanishingSums.Search.tupJob_split_iff
