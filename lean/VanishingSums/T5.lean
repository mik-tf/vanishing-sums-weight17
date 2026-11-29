import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T12
import VanishingSums.T3
import VanishingSums.T7a
import VanishingSums.P34

/-!
# M4, lemma T5' (`research/vanishing-sums/m4-design.md`, Sections 1.3 and 3)

`tupJob_sound`: every tuple `h` emitted by `tupJob` (hence by any `dfsJob` or `dfsH` call inside
it), for a candidate list `C` all of whose members pass `candOk`, is a minimal vanishing sum of
weight `w`. Route: `dfsH_spec`, `dfsJob_spec` read the emitted tuple back as
`f0 ++ shifted candidates` with the `inter` test as a statement about `properKeys`; T1 and T2
turn the Boolean filters into the CDK criteria (i) to (iii); P3a (`minimal_of_criteria`)
concludes. `hkey_sound`: the class under `hkey` is minimal of weight `w` too.

Extra hypotheses compared with the design statement (each a Prop or Bool `decide`able at
`N17`, `PR17`): `1 ≤ a`, `a ≤ w`, `f0.length = a`, every entry of `f0` divisible by `NmOf`,
`p ∣ N`, `mpOf PR p ∣ N`, `0 < N`, `PR` nodup and prime.
-/

namespace VanishingSums.Search
open scoped List

/-! ## Reading back the dfs -/

/-- The exponents of the tuple `f0 ++ ∑ shifted gs`, candidate `i` shifted by `(j + i) * shift`. -/
def catShift (N shift : Nat) : Nat → List (List Nat) → List Nat
  | _, [] => []
  | j, g :: gs => g.map (fun x => (x + j * shift) % N) ++ catShift N shift (j + 1) gs

theorem catShift_length (N shift : Nat) : ∀ (gs : List (List Nat)) (j : Nat),
    (catShift N shift j gs).length = (gs.map List.length).sum
  | [], _ => by simp [catShift]
  | g :: gs, j => by simp [catShift, catShift_length N shift gs (j + 1)]

/-- What a successful `dfs` branch means. -/
def Emit (N shift a : Nat) (cs : List (List Nat × List (List Int))) (left j rem : Nat)
    (h : List Nat) (inter : List (List Int)) (hout : List Nat) : Prop :=
  ∃ gks : List (List Nat × List (List Int)), gks.length = left ∧ (∀ gk ∈ gks, gk ∈ cs) ∧
    (gks.map (·.1.length)).sum = rem ∧ hout = h ++ catShift N shift j (gks.map (·.1)) ∧
    (a ≠ 1 → ∀ r ∈ inter, ∃ gk ∈ gks, r ∉ gk.2)

theorem Emit_step (N shift a : Nat) (cs : List (List Nat × List (List Int))) (left j rem : Nat)
    (h : List Nat) (inter : List (List Int)) (hout : List Nat)
    (gk : List Nat × List (List Int)) (hgk : gk ∈ cs) (hb : gk.1.length ≤ rem)
    (he : Emit N shift a cs left (j + 1) (rem - gk.1.length)
      (h ++ gk.1.map fun x => (x + j * shift) % N)
      (if a == 1 then inter else inter.filter fun r => gk.2.contains r) hout) :
    Emit N shift a cs (left + 1) j rem h inter hout := by
  obtain ⟨gks, hl, hmem, hsum, hout', hint⟩ := he
  refine ⟨gk :: gks, by simp [hl], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hgk
    · exact hmem x hx
  · simp only [List.map_cons, List.sum_cons]
    omega
  · rw [hout']
    simp [catShift, List.append_assoc]
  · intro ha r hr
    have ha' : ¬ (a == 1) = true := by simpa using ha
    rw [if_neg ha'] at hint
    by_cases hc : r ∈ gk.2
    · obtain ⟨gk', hg', hr'⟩ := hint ha r (List.mem_filter.2 ⟨hr, by simpa using hc⟩)
      exact ⟨gk', List.mem_cons_of_mem _ hg', hr'⟩
    · exact ⟨gk, List.mem_cons_self, hc⟩

theorem dfsH_spec (N shift a : Nat) (reach : List (List Nat))
    (cs : List (List Nat × List (List Int))) : ∀ (left j rem : Nat) (h : List Nat)
    (inter : List (List Int)) (hout : List Nat),
    hout ∈ dfsH N shift a reach cs left j rem h inter → Emit N shift a cs left j rem h inter hout := by
  intro left
  induction left with
  | zero =>
    intro j rem h inter hout hm
    simp only [dfsH] at hm
    by_cases hc : (rem == 0 && (a == 1 || inter.isEmpty)) = true
    · rw [if_pos hc] at hm
      have hh : hout = h := by simpa using hm
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at hc
      obtain ⟨hr, hc2⟩ := hc
      refine ⟨[], rfl, by simp, by simp [hr], by rw [hh]; simp [catShift], ?_⟩
      intro ha r hr'
      rcases hc2 with h1 | h1
      · exact absurd h1 ha
      · subst h1; simp at hr'
    · rw [if_neg hc] at hm; simp at hm
  | succ left ih =>
    intro j rem h inter hout hm
    simp only [dfsH, List.mem_flatMap] at hm
    obtain ⟨gk, hgk, hm⟩ := hm
    split at hm
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Emit_step N shift a cs left j rem h inter hout gk hgk hc.1 (ih _ _ _ _ _ hm)
    · simp at hm

theorem dfsJob_spec (N shift a : Nat) (reach : List (List Nat))
    (cs : List (List Nat × List (List Int))) : ∀ (pre : List Nat) (lo hi left j rem : Nat)
    (h : List Nat) (inter : List (List Int)) (hout : List Nat),
    hout ∈ dfsJob N shift a reach cs pre lo hi left j rem h inter →
      Emit N shift a cs left j rem h inter hout := by
  intro pre
  induction pre with
  | nil =>
    intro lo hi left j rem h inter hout hm
    cases left with
    | zero =>
      simp only [dfsJob] at hm
      exact dfsH_spec N shift a reach cs _ _ _ _ _ _ hm
    | succ left =>
      simp only [dfsJob, List.mem_flatMap] at hm
      obtain ⟨gk, hgk, hm⟩ := hm
      have hgk' : gk ∈ cs := List.mem_of_mem_drop (List.mem_of_mem_take hgk)
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact Emit_step N shift a cs left j rem h inter hout gk hgk' hc.1
          (dfsH_spec N shift a reach cs _ _ _ _ _ _ hm)
      · simp at hm
  | cons i pre ih =>
    intro lo hi left j rem h inter hout hm
    cases left with
    | zero => simp [dfsJob] at hm
    | succ left =>
      cases hcs : cs[i]? with
      | none => simp [dfsJob, hcs] at hm
      | some gk =>
        have hgk : gk ∈ cs := List.mem_of_getElem? hcs
        simp only [dfsJob, hcs] at hm
        split at hm
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact Emit_step N shift a cs left j rem h inter hout gk hgk hc.1 (ih _ _ _ _ _ _ _ _ hm)
        · simp at hm

/-! ## From the Boolean filters to the CDK criteria -/

theorem candOk_props {N : Nat} {PR : List Nat} {p a : Nat} {f0 g : List Nat}
    (h : candOk N PR p a f0 g = true) :
    (∀ x ∈ g, x < N) ∧ (∀ x ∈ g, NmOf N PR p ∣ x) ∧ a ≤ g.length ∧
      msVec (qsOf PR p) (NmOf N PR p) g = msVec (qsOf PR p) (NmOf N PR p) f0 ∧
      hasVP (qsOf PR p) (NmOf N PR p) g = false := by
  simp only [candOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, fun x hx => Nat.dvd_of_mod_eq_zero (h2 x hx), h3, h4, h5⟩

theorem candSound_full {N : Nat} {PR : List Nat} {p a : Nat} {f0 : List Nat}
    {C : List (List Nat)} (h : candSound N PR p a f0 C 0 C.length = true) :
    ∀ g ∈ C, candOk N PR p a f0 g = true := by
  unfold candSound at h
  simp only [List.drop_zero, Nat.sub_zero, List.take_length, List.all_eq_true] at h
  exact h

theorem sum_ofExps (ζ : ℂ) (S : List Nat) : (ofExps ζ S).sum = (S.map fun x => ζ ^ x).sum := by
  simp [ofExps]

theorem ofExps_append' (ζ : ℂ) (A B : List Nat) : ofExps ζ (A ++ B) = ofExps ζ A + ofExps ζ B := by
  simp [ofExps, Multiset.coe_add]

theorem sub_decomp (ζ : ℂ) (S : List Nat) (t : Multiset ℂ) (ht : t ≤ ofExps ζ S) :
    ∃ s : List Nat, s <+~ S ∧ t = ofExps ζ s := by
  induction t using Quotient.inductionOn with
  | _ t' =>
    have h1 : t' <+~ S.map (fun x => ζ ^ x) := Multiset.coe_le.1 ht
    obtain ⟨l, hl, hl2⟩ := h1
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.1 hl2
    exact ⟨l', hl'.subperm, Multiset.coe_eq_coe.2 hl.symm⟩

theorem catShift_val (N shift : Nat) (ζ : ℂ) (hζ : ζ ^ N = 1) :
    ∀ (gs : List (List Nat)) (j : Nat), ofExps ζ (catShift N shift j gs) =
      ∑ i ∈ Finset.range gs.length,
        (ofExps ζ (gs.getD i [])).map (fun x => (ζ ^ shift) ^ (j + i) * x)
  | [], j => by simp [catShift, ofExps]
  | g :: gs, j => by
    rw [catShift, ofExps_append', catShift_val N shift ζ hζ gs (j + 1)]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show j + (i + 1) = j + 1 + i by omega]
      simp
    · simp only [Nat.add_zero, List.getD_cons_zero]
      unfold ofExps
      rw [Multiset.map_coe, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      rw [← pow_eq_pow_mod _ hζ, pow_add, ← pow_mul, mul_comm shift j]
      ring

/-- The tuple level statement: `f0` and the candidates `gs` give a minimal vanishing sum. -/
theorem minimal_of_tuple (N : Nat) (PR : List Nat) (p a : Nat) (f0 : List Nat)
    (gs : List (List Nat)) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N)
    (hnd : PR.Nodup) (hpr : ∀ q ∈ PR, q.Prime) (hp : p ∈ PR) (hpN : p ∣ N)
    (hmN : mpOf PR p ∣ N) (ha1 : 1 ≤ a) (hlen0 : f0.length = a)
    (hf0 : ∀ x ∈ f0, NmOf N PR p ∣ x) (hf0ok : f0Ok N PR p a f0 = true)
    (hgs : ∀ g ∈ gs, candOk N PR p a f0 g = true) (hgl : gs.length = p - 1)
    (hinter : 1 < a → ∀ r ∈ properKeys (qsOf PR p) (NmOf N PR p) f0,
      ∃ g ∈ gs, r ∉ properKeys (qsOf PR p) (NmOf N PR p) g) :
    IsMinimalVanishing (ofExps ζ (f0 ++ catShift N (N / p) 1 gs)) := by
  have hpP : p.Prime := hpr p hp
  set qs := qsOf PR p with hqs
  set Nm := NmOf N PR p with hNmdef
  set mp := mpOf PR p with hmpdef
  have hqs_nd : qs.Nodup := hnd.filter _
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => hpr q (List.mem_filter.1 hq).1
  have hmp : mp = qs.prod := mpOf_eq_prod PR p
  have hNm : N = Nm * mp := by
    rw [hNmdef, hmpdef, NmOf]; exact (Nat.div_mul_cancel hmN).symm
  have hmp_pos : 0 < mp := by
    rw [hmp]; exact List.prod_pos (fun a ha => (hqs_pr a ha).pos)
  have hNm_pos : 0 < Nm := by
    rcases Nat.eq_zero_or_pos Nm with h0 | h0
    · rw [h0] at hNm; omega
    · exact h0
  have hζ' : IsPrimitiveRoot ζ (Nm * qs.prod) := by rw [← hmp, ← hNm]; exact hζ
  have hζ1 : ζ ^ N = 1 := hζ.pow_eq_one
  have hZ := msVec_zero_iff qs hqs_nd hqs_pr Nm hNm_pos ζ hζ'
  have hEQ := msVec_eq_iff qs hqs_nd hqs_pr Nm hNm_pos ζ hζ'
  have hpm : ¬ p ∣ mp := by
    rw [hmp]
    refine not_dvd_prod p hpP qs hqs_pr ?_
    intro hm
    have := (List.mem_filter.1 hm).2
    simp at this
  set ζp := ζ ^ (N / p) with hζpdef
  have hζp : IsPrimitiveRoot ζp p := hζ.pow hN (Nat.div_mul_cancel hpN).symm
  -- the sequence of subsidiary exponent lists
  let Sj : ℕ → List Nat := fun j => if j = 0 then f0 else gs.getD (j - 1) []
  have hSj_mem : ∀ j, j < p → j ≠ 0 → Sj j ∈ gs := by
    intro j hj hj0
    simp only [Sj, if_neg hj0]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hSj_div : ∀ j, j < p → ∀ x ∈ Sj j, Nm ∣ x := by
    intro j hj x hx
    by_cases hj0 : j = 0
    · simp only [Sj, if_pos hj0] at hx; exact hf0 x hx
    · exact (candOk_props (hgs _ (hSj_mem j hj hj0))).2.1 x hx
  let f : Fin p → Multiset ℂ := fun j => ofExps ζ (Sj j.val)
  -- the CDK sum is the tuple
  have hcdk : cdkSum p ζp f = ofExps ζ (f0 ++ catShift N (N / p) 1 gs) := by
    rw [ofExps_append', catShift_val N (N / p) ζ hζ1 gs 1, hgl]
    unfold cdkSum
    have h1 := Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (ofExps ζ (Sj j)).map (fun x => ζp ^ j * x)) p
    have h2 : ∑ j : Fin p, (f j).map (fun x => ζp ^ (j : ℕ) * x) =
        ∑ j : Fin p, (fun j : ℕ => (ofExps ζ (Sj j)).map (fun x => ζp ^ j * x)) (j : ℕ) := rfl
    rw [h2, h1]
    have h3 := Finset.sum_range_succ' (fun j : ℕ => (ofExps ζ (Sj j)).map (fun x => ζp ^ j * x))
      (p - 1)
    rw [Nat.sub_add_cancel hpP.one_lt.le] at h3
    rw [h3, add_comm]
    congr 1
    · simp [Sj, hζpdef]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Sj, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)]
      rw [add_comm 1 i]
  -- values
  have hval : ∀ j, j < p → (ofExps ζ (Sj j)).sum = (ofExps ζ f0).sum := by
    intro j hj
    by_cases hj0 : j = 0
    · simp [Sj, hj0]
    · have hc := (candOk_props (hgs _ (hSj_mem j hj hj0)))
      rw [sum_ofExps, sum_ofExps]
      exact (hEQ _ _ (hSj_div j hj) hf0).1 hc.2.2.2.1
  have hf0ok' := hf0ok
  unfold f0Ok at hf0ok'
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hf0ok'
  have hnz0 : (ofExps ζ f0).sum ≠ 0 := by
    rw [sum_ofExps]
    intro h0
    have := (hZ f0 hf0).2 h0
    rw [this] at hf0ok'
    simp at hf0ok'
  have hnoVP : ∀ S : List Nat, (∀ x ∈ S, Nm ∣ x) → hasVP qs Nm S = false →
      ∀ t ≤ ofExps ζ S, t ≠ 0 → t ≠ ofExps ζ S → t.sum ≠ 0 := by
    intro S hS hvp t ht ht0 htS hsum
    obtain ⟨s, hs, rfl⟩ := sub_decomp ζ S t ht
    have hpos : 0 < s.length := by
      rcases Nat.eq_zero_or_pos s.length with h0 | h0
      · exfalso; apply ht0; rw [List.length_eq_zero_iff.1 h0]; simp [ofExps]
      · exact h0
    have hlt : s.length < S.length := by
      rcases Nat.lt_or_ge s.length S.length with h0 | h0
      · exact h0
      · exfalso; apply htS
        exact ofExps_perm ζ (hs.perm_of_length_le h0)
    have hsd : ∀ x ∈ s, Nm ∣ x := fun x hx => hS x (hs.subset hx)
    rw [sum_ofExps] at hsum
    have hz := (hZ s hsd).2 hsum
    have : hasVP qs Nm S = true := (hasVP_iff qs Nm S).2 ⟨s, hs, hpos, hlt, hz⟩
    rw [hvp] at this; simp at this
  have hsingle : a = 1 → ∀ t ≤ ofExps ζ f0, t ≠ 0 → t ≠ ofExps ζ f0 → False := by
    intro ha t ht ht0 htS
    obtain ⟨s, hs, rfl⟩ := sub_decomp ζ f0 t ht
    have hpos : 0 < s.length := by
      rcases Nat.eq_zero_or_pos s.length with h0 | h0
      · exfalso; apply ht0; rw [List.length_eq_zero_iff.1 h0]; simp [ofExps]
      · exact h0
    have hlt : s.length < f0.length := by
      rcases Nat.lt_or_ge s.length f0.length with h0 | h0
      · exact h0
      · exfalso; apply htS
        exact ofExps_perm ζ (hs.perm_of_length_le h0)
    omega
  have hvp0 : 1 < a → hasVP qs Nm f0 = false := by
    intro h1
    rcases hf0ok' with ⟨_, h2⟩
    rcases h2 with h2 | h2
    · simp at h2; omega
    · exact h2
  rw [← hcdk]
  refine minimal_of_criteria p mp hpP hpm hmp_pos ζp hζp f ?_ ?_ ?_ ?_ ?_
  · intro j z hz
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Sj j.val, ζ ^ x = z := by simpa [f, ofExps] using hz
    obtain ⟨k, hk⟩ := hSj_div j.val j.isLt x hx
    rw [← pow_mul, hk, mul_assoc, mul_left_comm, ← hNm, pow_mul', hζ1, one_pow]
  · intro i j
    rw [show f i = ofExps ζ (Sj i.val) from rfl, show f j = ofExps ζ (Sj j.val) from rfl,
      hval _ i.isLt, hval _ j.isLt]
  · intro j
    show (ofExps ζ (Sj j.val)).sum ≠ 0
    rw [hval _ j.isLt]; exact hnz0
  · intro j
    show ∀ t ≤ ofExps ζ (Sj j.val), t ≠ 0 → t ≠ ofExps ζ (Sj j.val) → t.sum ≠ 0
    by_cases hj0 : j.val = 0
    · have e : Sj j.val = f0 := by simp [Sj, hj0]
      rw [e]
      by_cases ha : a = 1
      · intro t ht ht0 htS; exact (hsingle ha t ht ht0 htS).elim
      · exact hnoVP f0 hf0 (hvp0 (by omega))
    · have hm := hSj_mem j.val j.isLt hj0
      exact hnoVP _ (hSj_div j.val j.isLt) (candOk_props (hgs _ hm)).2.2.2.2
  · rintro ⟨z, hz⟩
    obtain ⟨t0, ht0, ht00, ht0f, ht0z⟩ := hz ⟨0, hpP.pos⟩
    have e0 : f ⟨0, hpP.pos⟩ = ofExps ζ f0 := by simp [f, Sj]
    rw [e0] at ht0 ht0f
    by_cases ha : a = 1
    · exact hsingle ha t0 ht0 ht00 ht0f
    · obtain ⟨s0, hs0, rfl⟩ := sub_decomp ζ f0 t0 ht0
      have hpos : 0 < s0.length := by
        rcases Nat.eq_zero_or_pos s0.length with h0 | h0
        · exfalso; apply ht00; rw [List.length_eq_zero_iff.1 h0]; simp [ofExps]
        · exact h0
      have hlt : s0.length < f0.length := by
        rcases Nat.lt_or_ge s0.length f0.length with h0 | h0
        · exact h0
        · exfalso; apply ht0f
          exact ofExps_perm ζ (hs0.perm_of_length_le h0)
      have hr0 : msVec qs Nm s0 ∈ properKeys qs Nm f0 :=
        (properKeys_spec qs Nm f0 _).2 ⟨s0, hs0, hpos, hlt, rfl⟩
      obtain ⟨g, hg, hrg⟩ := hinter (by omega) _ hr0
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 hg
      have hip : i + 1 < p := by omega
      obtain ⟨t, ht, htn0, htf, htz⟩ := hz ⟨i + 1, hip⟩
      have e1 : f ⟨i + 1, hip⟩ = ofExps ζ g := by
        simp only [f, Sj, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)]
        rw [List.getD_eq_getElem _ _ hi, hgi]
      rw [e1] at ht htf
      obtain ⟨s, hs, rfl⟩ := sub_decomp ζ g t ht
      have hspos : 0 < s.length := by
        rcases Nat.eq_zero_or_pos s.length with h0 | h0
        · exfalso; apply htn0; rw [List.length_eq_zero_iff.1 h0]; simp [ofExps]
        · exact h0
      have hslt : s.length < g.length := by
        rcases Nat.lt_or_ge s.length g.length with h0 | h0
        · exact h0
        · exfalso; apply htf
          exact ofExps_perm ζ (hs.perm_of_length_le h0)
      have hgd := (candOk_props (hgs g hg)).2.1
      have hsd : ∀ x ∈ s, Nm ∣ x := fun x hx => hgd x (hs.subset hx)
      have hs0d : ∀ x ∈ s0, Nm ∣ x := fun x hx => hf0 x (hs0.subset hx)
      have hveq : msVec qs Nm s = msVec qs Nm s0 := by
        rw [hEQ s s0 hsd hs0d, ← sum_ofExps, ← sum_ofExps, htz, ht0z]
      apply hrg
      rw [← hveq]
      exact (properKeys_spec qs Nm g _).2 ⟨s, hs, hspos, hslt, rfl⟩

/-- T5'. Every tuple emitted by `tupJob`, for a candidate list whose members all pass `candOk`,
is minimal vanishing of weight `w`. -/
theorem tupJob_sound (N : Nat) (PR : List Nat) (w p a : Nat) (f0 : List Nat)
    (C : List (List Nat)) (pre : List Nat) (lo hi : Nat) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hnd : PR.Nodup) (hpr : ∀ q ∈ PR, q.Prime)
    (hp : p ∈ PR) (hpN : p ∣ N) (hmN : mpOf PR p ∣ N) (ha1 : 1 ≤ a) (haw : a ≤ w)
    (hlen0 : f0.length = a) (hf0 : f0.all (· % NmOf N PR p == 0) = true)
    (hC : ∀ g ∈ C, candOk N PR p a f0 g = true) :
    ∀ h ∈ tupJob N PR w p a f0 C pre lo hi,
      IsMinimalVanishing (ofExps ζ h) ∧ h.length = w := by
  intro h hh
  unfold tupJob at hh
  by_cases hok : (!f0Ok N PR p a f0) = true
  · rw [if_pos hok] at hh; simp at hh
  · rw [if_neg hok] at hh
    have hok' : f0Ok N PR p a f0 = true := by simpa using hok
    simp only [] at hh
    obtain ⟨gks, hgl, hmem, hsum, hout, hint⟩ := dfsJob_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh
    have hcs : ∀ gk ∈ gks, ∃ g ∈ C, gk = (g, if 1 < a then
        properKeys (qsOf PR p) (NmOf N PR p) g else []) := by
      intro gk hgk
      obtain ⟨g, hg, hgg⟩ := List.mem_map.1 (hmem gk hgk)
      exact ⟨g, hg, hgg.symm⟩
    have hf0' : ∀ x ∈ f0, NmOf N PR p ∣ x := by
      intro x hx
      have := List.all_eq_true.1 hf0 x hx
      simpa using Nat.dvd_of_mod_eq_zero (by simpa using this)
    have hgs : ∀ g ∈ gks.map (·.1), candOk N PR p a f0 g = true := by
      intro g hg
      obtain ⟨gk, hgk, rfl⟩ := List.mem_map.1 hg
      obtain ⟨g', hg', rfl⟩ := hcs gk hgk
      exact hC g' hg'
    have hmin := minimal_of_tuple N PR p a f0 (gks.map (·.1)) ζ hζ hN hnd hpr hp hpN hmN ha1
      hlen0 hf0' hok' hgs (by simpa using hgl) (by
        intro h1 r hr
        have h2 := hint (by omega) r (by simpa [h1] using hr)
        obtain ⟨gk, hgk, hrg⟩ := h2
        obtain ⟨g', hg', rfl⟩ := hcs gk hgk
        refine ⟨g', ?_, by simpa [h1] using hrg⟩
        exact List.mem_map.2 ⟨_, hgk, rfl⟩)
    have hlen : h.length = w := by
      rw [hout, List.length_append, catShift_length, List.map_map, hlen0]
      have : (List.map (List.length ∘ fun x => x.1) gks) = gks.map (·.1.length) := by
        simp [Function.comp_def]
      rw [this, hsum]
      omega
    rw [hout]
    exact ⟨hmin, by rw [← hout]; exact hlen⟩

theorem tupJob_sound_of_candSound (N : Nat) (PR : List Nat) (w p a : Nat) (f0 : List Nat)
    (C : List (List Nat)) (pre : List Nat) (lo hi : Nat) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hnd : PR.Nodup) (hpr : ∀ q ∈ PR, q.Prime)
    (hp : p ∈ PR) (hpN : p ∣ N) (hmN : mpOf PR p ∣ N) (ha1 : 1 ≤ a) (haw : a ≤ w)
    (hlen0 : f0.length = a) (hf0 : f0.all (· % NmOf N PR p == 0) = true)
    (hC : candSound N PR p a f0 C 0 C.length = true) :
    ∀ h ∈ tupJob N PR w p a f0 C pre lo hi,
      IsMinimalVanishing (ofExps ζ h) ∧ h.length = w :=
  tupJob_sound N PR w p a f0 C pre lo hi ζ hζ hN hnd hpr hp hpN hmN ha1 haw hlen0 hf0
    (candSound_full hC)

/-- Under `hkey`: the shifted, sorted class of an emitted tuple is minimal of weight `w`
(`hkey N h x0 = pack (isort (h.map fun s => (s + N - x0) % N))` by `rfl`). -/
theorem hkey_minimal (N : Nat) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N)
    (h : List Nat) (hmin : IsMinimalVanishing (ofExps ζ h)) (x0 : Nat) (hx0 : x0 ≤ N) :
    IsMinimalVanishing (ofExps ζ (isort (h.map fun s => (s + N - x0) % N))) := by
  have hζ1 : ζ ^ N = 1 := hζ.pow_eq_one
  rw [ofExps_perm ζ (isort_perm _)]
  have e : (h.map fun s => (s + N - x0) % N) = shiftL N (N - x0) h := by
    unfold shiftL
    apply List.map_congr_left
    intro s _
    congr 1
    omega
  rw [e, ofExps_shiftL hζ1]
  refine minimal_of_rotEquiv hmin ⟨ζ ^ (N - x0), ⟨N, hN, ?_⟩, rfl⟩
  rw [← pow_mul, mul_comm, pow_mul, hζ1, one_pow]

theorem tupJob_hkey_sound (N : Nat) (PR : List Nat) (w p a : Nat) (f0 : List Nat)
    (C : List (List Nat)) (pre : List Nat) (lo hi : Nat) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hnd : PR.Nodup) (hpr : ∀ q ∈ PR, q.Prime)
    (hp : p ∈ PR) (hpN : p ∣ N) (hmN : mpOf PR p ∣ N) (ha1 : 1 ≤ a) (haw : a ≤ w)
    (hlen0 : f0.length = a) (hf0 : f0.all (· % NmOf N PR p == 0) = true)
    (hC : ∀ g ∈ C, candOk N PR p a f0 g = true) (h : List Nat)
    (hh : h ∈ tupJob N PR w p a f0 C pre lo hi) (x0 : Nat) (hx0 : x0 ≤ N) :
    IsMinimalVanishing (ofExps ζ (isort (h.map fun s => (s + N - x0) % N))) ∧
      (isort (h.map fun s => (s + N - x0) % N)).length = w := by
  obtain ⟨hm, hl⟩ := tupJob_sound N PR w p a f0 C pre lo hi ζ hζ hN hnd hpr hp hpN hmN ha1 haw
    hlen0 hf0 hC h hh
  refine ⟨hkey_minimal N ζ hζ hN h hm x0 hx0, ?_⟩
  rw [(isort_perm _).length_eq, List.length_map, hl]

#print axioms tupJob_sound
#print axioms tupJob_hkey_sound
#print axioms tupJob_sound_of_candSound
#print axioms hkey_minimal

end VanishingSums.Search
