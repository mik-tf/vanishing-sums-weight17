import Mathlib
import VanishingSums.Defs
import VanishingSums.Search
import VanishingSums.Cert
import VanishingSums.T3
import VanishingSums.T6
import VanishingSums.P34
import VanishingSums.T7a
import VanishingSums.T7b

/-!
# M3, item T7c: one block is an `ecand` output; all blocks give a raw candidate
(`research/vanishing-sums/t7-strategy.md`, Section 2.4, 2.5 and Section 5, brief 4)

* `piece_mem`: for a block `P` of `f0` and the matching piece `Q` of `g` with `P - Q` minimal
  vanishing, `Q` is (up to permutation) an output of `ecand` on the lower classes `cls`.
  Proved for `Search.ecand`, the function `Cert.rawChunk` (and so `candCompl`) uses. The lower
  class is obtained from `hcls`, in the `Cert`-facing form (window `card Y + (p - 2) ≤ w`, the
  sum in `μ_{mpOf}`); the exponents of the class are divisible by `Nm` by `rot_mu`.
* `Q_ne_nil`: no piece is empty.
* `cand_raw`: some element of the full raw list (all set partitions of `f0`, all of `cls` in
  every block; this is `rawFull` of Section 5.1, written out) is a permutation of `g`.
-/

namespace VanishingSums

open Search

theorem zeta_half {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N17) : ζ ^ (N17 / 2) = -1 := by
  have hN : N17 = N17 / 2 * 2 := by unfold N17; norm_num
  exact (hζ.pow (by unfold N17; norm_num) hN).eq_neg_one_of_two_right

theorem ofExps_append (ζ : ℂ) (l l' : List ℕ) : ofExps ζ (l ++ l') = ofExps ζ l + ofExps ζ l' := by
  unfold ofExps
  rw [List.map_append]
  exact (Multiset.coe_add _ _).symm

theorem card_ofExps (ζ : ℂ) (l : List ℕ) : Multiset.card (ofExps ζ l) = l.length := by
  simp [ofExps]

theorem ofExps_negShift {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N17) (Q : List ℕ) :
    ofExps ζ (Q.map fun x => (x + N17 / 2) % N17) = (ofExps ζ Q).map (fun x => -x) := by
  unfold ofExps
  simp only [Multiset.map_coe, List.map_map]
  refine congrArg _ ?_
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  rw [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add, zeta_half hζ]
  ring

theorem ofExps_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N17) (l : List ℕ) :
    ∀ z ∈ ofExps ζ l, z ^ N17 = 1 := by
  intro z hz
  unfold ofExps at hz
  rw [Multiset.mem_coe, List.mem_map] at hz
  obtain ⟨k, _, rfl⟩ := hz
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem ofExps_sorou {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N17) (l : List ℕ) : IsSorou (ofExps ζ l) :=
  fun z hz => ⟨N17, by unfold N17; norm_num, ofExps_pow hζ l z hz⟩

theorem length_ex (ζ : ℂ) (m : Multiset ℂ) : (ex ζ N17 m).length = Multiset.card m := by
  simp [ex]

theorem ex_subperm {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N17) {l : List ℕ} (hl : ∀ x ∈ l, x < N17)
    {t : Multiset ℂ} (ht : t ≤ ofExps ζ l) : List.Subperm (ex ζ N17 t) l := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 ht
  have h1 := ex_add ζ N17 t u
  rw [← hu] at h1
  have h2 := ex_ofExps hζ hl
  have h3 : (ex ζ N17 t ++ ex ζ N17 u).Perm l := h1.symm.trans h2
  exact (List.sublist_append_left _ _).subperm.trans h3.subperm

theorem ofExps_ex_le {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N17) {l : List ℕ} {t : Multiset ℂ}
    (ht : t ≤ ofExps ζ l) : ofExps ζ (ex ζ N17 t) = t :=
  ofExps_ex hζ (by unfold N17; norm_num)
    (fun z hz => ofExps_pow hζ l z (Multiset.mem_of_le ht hz))

theorem le_sum_mem : ∀ (l : List (Multiset ℂ)) (m : Multiset ℂ), m ∈ l → m ≤ l.sum
  | [], m, h => by simp at h
  | a :: l, m, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Multiset.le_add_right _ _
    · exact (le_sum_mem l m h).trans (Multiset.le_add_left _ _)

theorem flat_ex (ζ : ℂ) (T : List ℕ → List ℕ) (hT : ∀ l, (T l).Perm l) :
    ∀ L : List (Multiset ℂ), ((L.map fun m => T (ex ζ N17 m)).flatten).Perm (ex ζ N17 L.sum)
  | [] => by simp [ex]
  | m :: L => by
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    exact ((hT _).append (flat_ex ζ T hT L)).trans (ex_add ζ N17 m L.sum).symm

theorem forall₂_of_forall {α β γ : Type} {R : α → β → Prop} (f : γ → α) (g : γ → β) :
    ∀ L : List γ, (∀ y ∈ L, R (f y) (g y)) → List.Forall₂ R (L.map f) (L.map g)
  | [], _ => List.Forall₂.nil
  | y :: L, h => List.Forall₂.cons (h y (by simp))
      (forall₂_of_forall f g L fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem forall₂_pieces (E : List ℕ → List (List ℕ)) : ∀ (bs' as' : List (List ℕ)),
    List.Forall₂ (fun q P => ∃ g ∈ E P, g.Perm q) as' bs' →
    ∃ gs : List (List ℕ), List.Forall₂ (fun g E' => g ∈ E') gs (bs'.map E) ∧
      List.Forall₂ List.Perm gs as'
  | [], as', h => by
    cases h
    exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | P :: bs', as', h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨g, hg, hgp⟩ := h1
      obtain ⟨gs, hgs, hgs'⟩ := forall₂_pieces E bs' _ h2
      exact ⟨g :: gs, List.Forall₂.cons hg hgs, List.Forall₂.cons hgp hgs'⟩

theorem flatten_perm_of_forall₂ {gs as' : List (List ℕ)} (h : List.Forall₂ List.Perm gs as') :
    gs.flatten.Perm as'.flatten := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons h1 _ ih => simpa using h1.append ih

theorem window_le (w p a : ℕ) (h3 : 3 ≤ p) (ha : 1 ≤ a) (hpa : p * a ≤ w) :
    a + bmaxOf w p a + (p - 2) ≤ w := by
  unfold bmaxOf
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have e1 : q + 2 - 1 = q + 1 := by omega
  have e2 : q + 2 - 2 = q := by omega
  have h2 : (q + 2) * a = (q + 1) * a + a := by ring
  have h4 : q + a ≤ (q + 1) * a := by nlinarith
  simp only [e1, e2]
  omega

theorem mod_aux1 (N p0 s u : ℕ) (hs : (s + u) % N = p0) (hsN : s < N) :
    (p0 + N - s) % N % N = u % N := by
  rw [Nat.mod_mod]
  have h1 : (p0 + N - s) + s ≡ u + s [MOD N] := by
    have e : p0 + N - s + s = p0 + N := by omega
    rw [e]
    have h2 : p0 ≡ s + u [MOD N] := by
      rw [← hs]; exact Nat.mod_modEq _ _
    have h3 : p0 + N ≡ p0 [MOD N] := by simp [Nat.ModEq]
    exact h3.trans (h2.trans (by rw [Nat.add_comm]))
  exact Nat.ModEq.add_right_cancel' s h1

theorem mod_aux2 (N h x : ℕ) (hN : 2 * h = N) (hx : x < N) : ((x + h) % N + h) % N = x := by
  rw [Nat.mod_add_mod, show x + h + h = x + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-! ## One block -/

theorem ofExps_negShift_gen {ζ : ℂ} {N half : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (hh : ζ ^ half = -1) (Q : List ℕ) :
    ofExps ζ (Q.map fun x => (x + half) % N) = (ofExps ζ Q).map (fun x => -x) := by
  unfold ofExps
  simp only [Multiset.map_coe, List.map_map]
  refine congrArg _ ?_
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  rw [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add, hh]
  ring

theorem piece_mem_gen (ζ : ℂ) (N half Nm mp : ℕ) (hNpos : 0 < N) (hN : N = Nm * mp)
    (hhalf : 2 * half = N) (hNmh : Nm ∣ half) (hζ : IsPrimitiveRoot ζ N) (hζh : ζ ^ half = -1)
    (cls : List (List ℕ)) (bmax : ℕ) (P Q : List ℕ) (hPs : P.Pairwise (· ≤ ·)) (hPne : P ≠ [])
    (hP : ∀ x ∈ P, x < N ∧ Nm ∣ x) (hQ : ∀ x ∈ Q, x < N ∧ Nm ∣ x)
    (hQne : Q ≠ []) (hQb : Q.length ≤ bmax)
    (hcls : ∀ Y : Multiset ℂ, IsMinimalVanishing Y → Multiset.card Y ≤ P.length + bmax →
      (∀ z ∈ Y, z ^ mp = 1) →
      ∃ S ∈ cls, 0 ∈ S ∧ (∀ x ∈ S, x < N) ∧ RotEquiv (ofExps ζ S) Y)
    (hY : IsMinimalVanishing (ofExps ζ P + (ofExps ζ Q).map (fun x => -x))) :
    ∃ g ∈ ecand N (half) (Nm) cls P bmax, g.Perm Q := by
  have hNmN : Nm ∣ N := ⟨mp, hN⟩
  have hQ'dvd : ∀ y ∈ Q.map (fun x => (x + half) % N), y < N ∧ Nm ∣ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨Nat.mod_lt _ hNpos, (Nat.dvd_mod_iff hNmN).2 (dvd_add (hQ x hx).2 hNmh)⟩
  have hYexp : ofExps ζ (P ++ Q.map (fun x => (x + half) % N)) =
      ofExps ζ P + (ofExps ζ Q).map (fun x => -x) := by
    rw [ofExps_append, ofExps_negShift_gen hζ hζh]
  have hYlt : ∀ y ∈ P ++ Q.map (fun x => (x + half) % N), y < N := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact (hP y h).1
    · exact (hQ'dvd y h).1
  have hYmu : ∀ z ∈ ofExps ζ (P ++ Q.map (fun x => (x + half) % N)),
      z ^ mp = 1 := by
    intro z hz
    unfold ofExps at hz
    rw [Multiset.mem_coe, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hd : Nm ∣ y := by
      rcases List.mem_append.1 hy with h | h
      · exact (hP y h).2
      · exact (hQ'dvd y h).2
    obtain ⟨k, rfl⟩ := hd
    rw [← pow_mul, mul_right_comm, ← hN, pow_mul, hζ.pow_eq_one, one_pow]
  have hYmin : IsMinimalVanishing (ofExps ζ (P ++ Q.map (fun x => (x + half) % N))) := by
    rw [hYexp]; exact hY
  have hcardY : Multiset.card (ofExps ζ (P ++ Q.map (fun x => (x + half) % N))) =
      P.length + Q.length := by
    rw [card_ofExps]; simp
  obtain ⟨S, hS, hS0, hSlt, hrot⟩ := hcls _ hYmin (by rw [hcardY]; omega) hYmu
  obtain ⟨u, hu⟩ := (rotEquiv_iff_perm_shift hNpos hζ hSlt hYlt).1 hrot
  have hlen : S.length = P.length + Q.length := by
    have := hu.length_eq
    simp [shiftL_length] at this
    omega
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  have hp0P : P.headD 0 ∈ P := by
    cases P with
    | nil => exact absurd rfl hPne
    | cons a r => simp
  have hp0Y : P.headD 0 ∈ shiftL N u S := hu.subset (List.mem_append_left _ hp0P)
  obtain ⟨s, hsS, hs⟩ := List.mem_map.1 hp0Y
  have hsN := hSlt s hsS
  obtain ⟨t, ht⟩ : ∃ t, t = (P.headD 0 + N - s) % N := ⟨_, rfl⟩
  have htu : t % N = u % N := by
    rw [ht]
    exact mod_aux1 N _ s u hs hsN
  have hshift : shiftL N t S = shiftL N u S := shiftL_congr N htu S
  have hsorted : (isort (S.map fun y => (y + t) % N)).Perm
      (P ++ Q.map (fun x => (x + half) % N)) :=
    (isort_perm _).trans (by
      show (shiftL N t S).Perm _
      rw [hshift]; exact hu.symm)
  obtain ⟨rest, hrest, hrp⟩ := msDiff_complete _ P _ (isort_pairwise _) hPs hsorted.symm
  have hgQ : (rest.map fun x => (x + half) % N).Perm Q := by
    have h1 := hrp.map (fun x => (x + half) % N)
    have h2 : (Q.map (fun x => (x + half) % N)).map (fun x => (x + half) % N) = Q := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id Q]
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp, id]
      exact mod_aux2 N (half) x hhalf (hQ x hx).1
    rwa [h2] at h1
  refine ⟨isort (rest.map fun x => (x + half) % N), ?_, (isort_perm _).trans hgQ⟩
  simp only [ecand, List.mem_flatMap]
  refine ⟨S, hS, ?_⟩
  rw [if_pos (by simp; omega), List.mem_filterMap]
  refine ⟨s, mem_dedupS.2 hsS, ?_⟩
  rw [← ht, hrest]
  simp only []
  rw [if_pos]
  rw [List.all_eq_true]
  intro x hx
  have hxQ : x ∈ Q := hgQ.subset hx
  simpa using Nat.mod_eq_zero_of_dvd (hQ x hxQ).2

theorem piece_mem (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    (cls : List (List ℕ)) (bmax : ℕ) (P Q : List ℕ) (hPs : P.Pairwise (· ≤ ·)) (hPne : P ≠ [])
    (hP : ∀ x ∈ P, x < N17 ∧ NmOf N17 PR17 p ∣ x) (hQ : ∀ x ∈ Q, x < N17 ∧ NmOf N17 PR17 p ∣ x)
    (hQne : Q ≠ []) (hQb : Q.length ≤ bmax)
    (hcls : ∀ Y : Multiset ℂ, IsMinimalVanishing Y → Multiset.card Y ≤ P.length + bmax →
      (∀ z ∈ Y, z ^ mpOf PR17 p = 1) →
      ∃ S ∈ cls, 0 ∈ S ∧ (∀ x ∈ S, x < N17) ∧ RotEquiv (ofExps ζ S) Y)
    (hY : IsMinimalVanishing (ofExps ζ P + (ofExps ζ Q).map (fun x => -x))) :
    ∃ g ∈ ecand N17 (N17 / 2) (NmOf N17 PR17 p) cls P bmax, g.Perm Q :=
  piece_mem_gen ζ N17 (N17 / 2) (NmOf N17 PR17 p) (mpOf PR17 p) (by unfold N17; norm_num)
    (N17_eq_NmOf_mul hp h3) (by unfold N17; norm_num) (NmOf_dvd_half hp h3) hζ (zeta_half hζ)
    cls bmax P Q hPs hPne hP hQ hQne hQb hcls hY

theorem Q_ne_nil (ζ : ℂ) (f0 P Q : List ℕ) (hPle : List.Subperm P f0) (hPne : P ≠ [])
    (hi : (ofExps ζ f0).sum ≠ 0)
    (hii : ∀ t : List ℕ, List.Subperm t f0 → 0 < t.length → t.length < f0.length →
      (ofExps ζ t).sum ≠ 0)
    (hY : IsMinimalVanishing (ofExps ζ P + (ofExps ζ Q).map (fun x => -x))) : Q ≠ [] := by
  rintro rfl
  have hsum : (ofExps ζ P).sum = 0 := by
    have := hY.2.2.1
    simpa [ofExps] using this
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hPne
  rcases Nat.lt_or_ge P.length f0.length with hlt | hge
  · exact hii P hPle hpos hlt hsum
  · have hperm : P.Perm f0 := hPle.perm_of_length_le hge
    apply hi
    rw [← ofExps_perm ζ hperm]
    exact hsum

/-! ## All blocks -/

theorem cand_raw (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) (p : ℕ) (hp : p ∈ PR17) (h3 : 3 ≤ p)
    (w bmax : ℕ) (cls : List (List ℕ))
    (hcls : ∀ Y : Multiset ℂ, IsMinimalVanishing Y → Multiset.card Y + (p - 2) ≤ w →
      (∀ z ∈ Y, z ^ (N17 / NMOf N17 PR17 p) = 1) →
      ∃ S ∈ cls, 0 ∈ S ∧ (∀ x ∈ S, x < N17) ∧ RotEquiv (ofExps ζ S) Y)
    (f0 g : List ℕ) (hf0s : f0.Pairwise (· ≤ ·))
    (hf0 : ∀ x ∈ f0, x < N17 ∧ NmOf N17 PR17 p ∣ x)
    (hg : ∀ x ∈ g, x < N17 ∧ NmOf N17 PR17 p ∣ x)
    (hval : (ofExps ζ g).sum = (ofExps ζ f0).sum) (hi : (ofExps ζ f0).sum ≠ 0)
    (hii0 : ∀ t : List ℕ, List.Subperm t f0 → 0 < t.length → t.length < f0.length →
      (ofExps ζ t).sum ≠ 0)
    (hiig : ∀ t : List ℕ, List.Subperm t g → 0 < t.length → t.length < g.length →
      (ofExps ζ t).sum ≠ 0)
    (hgb : g.length ≤ bmax) (hw : f0.length + bmax + (p - 2) ≤ w) :
    ∃ g' ∈ (setParts f0).flatMap (fun blocks => prodCands bmax
        (blocks.map fun P => ecand N17 (N17 / 2) (NmOf N17 PR17 p) cls P bmax)),
      g'.Perm g := by
  have hf0lt : ∀ x ∈ f0, x < N17 := fun x hx => (hf0 x hx).1
  have hglt : ∀ x ∈ g, x < N17 := fun x hx => (hg x hx).1
  have hnz : (ofExps ζ g).sum ≠ 0 := by rw [hval]; exact hi
  have hiiG : ∀ t : Multiset ℂ, t ≤ ofExps ζ g → t ≠ 0 → t ≠ ofExps ζ g → t.sum ≠ 0 := by
    intro t ht ht0 htg
    have hsub := ex_subperm hζ hglt ht
    have e := ofExps_ex_le hζ ht
    have hl1 : 0 < (ex ζ N17 t).length := by
      rw [length_ex]; exact Multiset.card_pos.2 ht0
    have hl2 : (ex ζ N17 t).length < g.length := by
      rw [length_ex, ← card_ofExps ζ g]
      exact Multiset.card_lt_card (lt_of_le_of_ne ht htg)
    have := hiig _ hsub hl1 hl2
    rwa [e] at this
  obtain ⟨L, hL1, hL2, hL3⟩ := split_minimal (ofExps ζ f0) (ofExps ζ g) (ofExps_sorou hζ f0)
    (ofExps_sorou hζ g) hval hnz hiiG
  let Pf : Multiset ℂ × Multiset ℂ → List ℕ := fun Y => isort (ex ζ N17 Y.1)
  let Qf : Multiset ℂ × Multiset ℂ → List ℕ := fun Y => ex ζ N17 Y.2
  have hY1 : ∀ Y ∈ L, Y.1 ≤ ofExps ζ f0 := by
    intro Y hY
    rw [← hL1]; exact le_sum_mem _ _ (List.mem_map_of_mem hY)
  have hY2 : ∀ Y ∈ L, Y.2 ≤ ofExps ζ g := by
    intro Y hY
    rw [← hL2]; exact le_sum_mem _ _ (List.mem_map_of_mem hY)
  have hPsub : ∀ Y ∈ L, List.Subperm (Pf Y) f0 := fun Y hY =>
    (isort_perm _).subperm.trans (ex_subperm hζ hf0lt (hY1 Y hY))
  have hQsub : ∀ Y ∈ L, List.Subperm (Qf Y) g := fun Y hY => ex_subperm hζ hglt (hY2 Y hY)
  have hPlen : ∀ Y, (Pf Y).length = Multiset.card Y.1 := fun Y => by
    simp only [Pf]; rw [(isort_perm _).length_eq, length_ex]
  have hPne : ∀ Y ∈ L, Pf Y ≠ [] := by
    intro Y hY h
    have h0 := hPlen Y
    rw [h] at h0
    have := (hL3 Y hY).1
    exact this (Multiset.card_eq_zero.1 h0.symm)
  have hYmin : ∀ Y ∈ L, IsMinimalVanishing (ofExps ζ (Pf Y) + (ofExps ζ (Qf Y)).map (fun x => -x)) := by
    intro Y hY
    have e1 : ofExps ζ (Pf Y) = Y.1 := by
      simp only [Pf]
      rw [ofExps_perm ζ (isort_perm _)]
      exact ofExps_ex_le hζ (hY1 Y hY)
    have e2 : ofExps ζ (Qf Y) = Y.2 := ofExps_ex_le hζ (hY2 Y hY)
    rw [e1, e2]
    exact (hL3 Y hY).2
  have hQne : ∀ Y ∈ L, Qf Y ≠ [] := fun Y hY =>
    Q_ne_nil ζ f0 (Pf Y) (Qf Y) (hPsub Y hY) (hPne Y hY) hi hii0 (hYmin Y hY)
  have hpieces : ∀ Y ∈ L, ∃ g'' ∈ ecand N17 (N17 / 2) (NmOf N17 PR17 p) cls (Pf Y) bmax,
      g''.Perm (Qf Y) := by
    intro Y hY
    refine piece_mem ζ hζ p hp h3 cls bmax (Pf Y) (Qf Y) (isort_pairwise _) (hPne Y hY)
      (fun x hx => hf0 x ((hPsub Y hY).subset hx)) (fun x hx => hg x ((hQsub Y hY).subset hx))
      (hQne Y hY) (le_trans (hQsub Y hY).length_le hgb) ?_ (hYmin Y hY)
    intro Y' hY' hcard hmu
    apply hcls Y' hY' _ (by rw [N17_div_NMOf hp h3]; exact hmu)
    have := (hPsub Y hY).length_le
    omega
  have hbsflat : ((L.map Pf).flatten).Perm f0 := by
    have := flat_ex ζ isort isort_perm (L.map Prod.fst)
    rw [List.map_map, hL1] at this
    exact this.trans (ex_ofExps hζ hf0lt)
  have hqsflat : ((L.map Qf).flatten).Perm g := by
    have := flat_ex ζ (fun l => l) (fun _ => List.Perm.refl _) (L.map Prod.snd)
    rw [List.map_map, hL2] at this
    exact this.trans (ex_ofExps hζ hglt)
  obtain ⟨bs', hbs', hbsp⟩ := setParts_complete f0 hf0s (L.map Pf) hbsflat
    (by
      intro b hb
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hb
      exact hPne Y hY)
    (by
      intro b hb
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hb
      exact isort_pairwise _)
  have hF : List.Forall₂ (fun q P => ∃ g'' ∈ ecand N17 (N17 / 2) (NmOf N17 PR17 p) cls P bmax,
      g''.Perm q) (L.map Qf) (L.map Pf) := forall₂_of_forall Qf Pf L hpieces
  obtain ⟨as', has', hF'⟩ := forall₂_perm hF hbsp
  obtain ⟨gs, hgs, hgsp⟩ := forall₂_pieces
    (fun P => ecand N17 (N17 / 2) (NmOf N17 PR17 p) cls P bmax) bs' as' hF'
  have hflat : gs.flatten.Perm g :=
    (flatten_perm_of_forall₂ hgsp).trans ((has'.flatten).trans hqsflat)
  refine ⟨gs.flatten, List.mem_flatMap.2 ⟨bs', hbs', ?_⟩, hflat⟩
  exact (mem_prodCands bmax _ _).2 ⟨gs, hgs, rfl, by rw [hflat.length_eq]; exact hgb⟩

#print axioms piece_mem
#print axioms Q_ne_nil
#print axioms cand_raw
#print axioms window_le

end VanishingSums
