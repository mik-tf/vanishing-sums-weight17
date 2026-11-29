import Mathlib
import VanishingSums.Defs

/-!
# Sanity lemma for the definitions of `Statement.lean`

`R_3 = {1, ω, ω²}` (ω a primitive cube root of unity) is a minimal vanishing sum of weight 3.
No `sorry`.
-/

namespace VanishingSums
open Complex

theorem R3_minimal (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    IsMinimalVanishing (ofExps ω [0, 1, 2]) ∧ weight (ofExps ω [0, 1, 2]) = 3 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_assoc] using this
  have hne : ω ≠ 1 := by
    intro h
    have := hω.pow_ne_one_of_pos_of_lt (l := 1) (by norm_num) (by norm_num)
    exact this (by simpa using h)
  have hne2 : ω ^ 2 ≠ 1 := hω.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
  have hn1 : ω ≠ -1 := by
    intro h; rw [h] at h3; norm_num at h3
  have hn2 : ω ^ 2 ≠ -1 := by
    intro h
    apply hn1
    have e : ω * ω ^ 2 = 1 := by rw [← pow_succ']; exact h3
    rw [h] at e; linear_combination -e
  have hz : ω ≠ 0 := hω.ne_zero (by norm_num)
  have hs : ofExps ω [0, 1, 2] = {1, ω, ω ^ 2} := by simp [ofExps]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz'
    rw [hs] at hz'
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz'
    refine ⟨3, by norm_num, ?_⟩
    rcases hz' with rfl | rfl | rfl
    · simp
    · exact h3
    · rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  · rw [hs]; simp
  · rw [hs]; simp [add_assoc]; linear_combination hsum
  · intro t ht h0 hts
    rw [hs] at ht hts
    have hp := Multiset.mem_powerset.2 ht
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.powerset_cons,
      Multiset.powerset_zero, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hp hts
    simp only [Multiset.cons_zero] at hp hts
    simp only [Multiset.mem_singleton, exists_eq_left] at hp
    rcases hp with ((h | rfl) | ⟨a, (rfl | rfl), rfl⟩) | ⟨a, ((rfl | rfl) | ⟨b, (rfl | rfl), rfl⟩), rfl⟩
    · exact (h0 h).elim
    · simp [hz]
    · simp [hz]
    · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro h
      have h' : ω * (ω + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact hz h''
      · exact hn1 (by linear_combination h'')
    · simp
    · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro h; exact hn2 (by linear_combination h)
    · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro h; exact hn1 (by linear_combination h)
    · exact (hts rfl).elim
  · simp [weight, ofExps]

/-- Negative test: `{1, -1} + {1, -1}` vanishes but is not minimal. -/
example : ¬ IsMinimalVanishing (({1, -1} : Multiset ℂ) + {1, -1}) := by
  rintro ⟨-, -, -, h⟩
  refine h {1, -1} (Multiset.le_add_right _ _) (by simp) ?_ (by simp)
  intro he; have := congrArg Multiset.card he; simp at this

end VanishingSums
