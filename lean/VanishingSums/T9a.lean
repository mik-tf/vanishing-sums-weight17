import VanishingSums.Search
import VanishingSums.Defs

/-! M4 T9a: pack/unpack round trip, see m4-design.md.

`pack l = foldl (fun a x => a * 2^19 + x) l.length l`, so the last entry of `l` is the lowest digit
and `unpack l.length (pack l) = l.reverse` (no hypothesis on the length digit is needed, the
seed lies above all digits). `pack` is injective on lists with entries below `2^19`, also across
different lengths. -/

namespace VanishingSums.Search

private theorem foldl_snoc (s x : Nat) (l : List Nat) :
    (l ++ [x]).foldl (fun a x => a * 524288 + x) s
      = l.foldl (fun a x => a * 524288 + x) s * 524288 + x := by
  simp [List.foldl_append]

private theorem foldl_shift (s : Nat) (l : List Nat) :
    l.foldl (fun a x => a * 524288 + x) s
      = s * 524288 ^ l.length + l.foldl (fun a x => a * 524288 + x) 0 := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (s * 524288 + x), ih (0 * 524288 + x), pow_succ]
    ring

private theorem foldl0_lt (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) :
    l.foldl (fun a x => a * 524288 + x) 0 < 524288 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x < 524288 := by have := h x (by simp); norm_num at this; omega
    have ih := ih (fun y hy => h y (by simp [hy]))
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_shift, pow_succ]
    have : (0 * 524288 + x) * 524288 ^ l.length + l.foldl (fun a x => a * 524288 + x) 0
        < 524288 ^ l.length * 524288 := by
      have h1 : (0 * 524288 + x + 1) * 524288 ^ l.length ≤ 524288 * 524288 ^ l.length :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact this

/-- Exact bound given by the definition (length digit on top). -/
theorem pack_lt (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) :
    pack l < (l.length + 1) * 524288 ^ l.length := by
  unfold pack
  rw [foldl_shift]
  have := foldl0_lt l h
  nlinarith

/-- Bound in the `2^(19 * (len+1))` form, when the length fits in one digit. -/
theorem pack_lt_pow (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) (hl : l.length < 2 ^ 19) :
    pack l < 2 ^ (19 * (l.length + 1)) := by
  have h1 := pack_lt l h
  have h2 : (l.length + 1) * 524288 ^ l.length ≤ 2 ^ 19 * 524288 ^ l.length :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 ^ (19 * (l.length + 1)) = 2 ^ 19 * 524288 ^ l.length := by
    rw [show 19 * (l.length + 1) = 19 * l.length + 19 by ring, pow_add, pow_mul]
    norm_num; ring
  omega

private theorem unpack_succ (w c : Nat) :
    unpack (w + 1) c = (c % 2 ^ 19) :: unpack w (c / 2 ^ 19) := by
  unfold unpack
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    rw [show 19 * (i + 1) = 19 + 19 * i by ring, pow_add, ← Nat.div_div_eq_div_mul]

private theorem unpack_foldl (s : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) :
    unpack l.length (l.foldl (fun a x => a * 524288 + x) s) = l.reverse := by
  induction l using List.reverseRecOn with
  | nil => simp [unpack]
  | append_singleton l x ih =>
    have hx : x < 2 ^ 19 := h x (by simp)
    have ih := ih (fun y hy => h y (by simp [hy]))
    rw [foldl_snoc, List.length_append, List.length_singleton, unpack_succ]
    have e1 : (l.foldl (fun a x => a * 524288 + x) s * 524288 + x) % 2 ^ 19 = x := by
      norm_num at hx ⊢; omega
    have e2 : (l.foldl (fun a x => a * 524288 + x) s * 524288 + x) / 2 ^ 19
        = l.foldl (fun a x => a * 524288 + x) s := by
      norm_num at hx ⊢; omega
    rw [e1, e2, ih]
    simp

theorem unpack_pack (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) :
    unpack l.length (pack l) = l.reverse := unpack_foldl _ l h

/-- Data convention: the packed list is the reverse of the decoded one. -/
theorem unpack_pack_rev (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) :
    unpack l.length (pack l.reverse) = l := by
  have := unpack_pack l.reverse (fun x hx => h x (List.mem_reverse.mp hx))
  simpa using this

private theorem pack_ge (l : List Nat) : l.length * 524288 ^ l.length ≤ pack l := by
  unfold pack; rw [foldl_shift]; omega

private theorem len_lt (l l' : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) (hlt : l.length < l'.length) :
    pack l < pack l' := by
  have h1 := pack_lt l h
  have h2 := pack_ge l'
  have h3 : 524288 ^ l.length ≤ 524288 ^ l'.length := Nat.pow_le_pow_right (by norm_num) hlt.le
  have h4 : (l.length + 1) * 524288 ^ l.length ≤ l'.length * 524288 ^ l'.length :=
    Nat.mul_le_mul (by omega) h3
  omega

theorem pack_inj_all (l l' : List Nat) (h : ∀ x ∈ l, x < 2 ^ 19) (h' : ∀ x ∈ l', x < 2 ^ 19)
    (e : pack l = pack l') : l = l' := by
  have hlen : l.length = l'.length := by
    rcases lt_trichotomy l.length l'.length with c | c | c
    · have := len_lt l l' h c; omega
    · exact c
    · have := len_lt l' l h' c; omega
  have a := unpack_pack l h
  have b := unpack_pack l' h'
  rw [← hlen, ← e, a] at b
  simpa using b

end VanishingSums.Search

#print axioms VanishingSums.Search.pack_lt
#print axioms VanishingSums.Search.pack_lt_pow
#print axioms VanishingSums.Search.unpack_pack
#print axioms VanishingSums.Search.unpack_pack_rev
#print axioms VanishingSums.Search.pack_inj_all
