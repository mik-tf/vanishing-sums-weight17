import Mathlib
import VanishingSums.Defs
import VanishingSums.Reduction
import VanishingSums.P3Proof
import VanishingSums.P4bProof
import VanishingSums.P4aProof

/-!
# P3 and P4: statements for the search proofs (M2 design, 2026-11-27)

Design: `research/vanishing-sums/p34-design.md`. Statements; bodies close with the primed proofs in P3Proof, P4aProof, P4bProof.

* P3 = [CDK, Proposition 2.3] (i) to (iii), split into the two directions the search needs:
  `minimal_of_criteria` (soundness of an accepted tuple) and `criteria_of_minimal`
  (completeness: the normal form of a minimal sum passes the tests).
* P4 = paper 7, Proposition 3, as its two pure-math pieces: `normal_form` (Step 1) and
  `split_minimal` (Step 3). The enumeration itself (Steps 2 and 4, canonical forms, exponents
  mod `N17`) belongs to the M3 search proof, not here.

CDK state Proposition 2.3 with `p` the top prime of the order of `h`. Without that, the
"only if" direction is false: `p = 3`, `m = 2`, `f₀ = {1, -1}`, `f₁ = f₂ = 0` gives the minimal
sum `{1, -1}` with `val f₀ = 0`. Here the top-prime condition is replaced by the weaker
`∀ j, f j ≠ 0`, which is what `normal_form` delivers and what the search's candidates satisfy.

Layout: this file imports `Defs` (definitions, including `cdkSum`), never `Statement`.
-/

namespace VanishingSums


/-! ## P3: minimality criteria ([CDK, Proposition 2.3] (i), (ii), (iii)) -/

/-- P3, "if" (soundness of an accepted tuple). Equal values, (i), (ii) and (iii) make
`∑ ζp^j f_j` minimal vanishing. No nonemptiness hypothesis is needed: (i) implies it. -/
theorem minimal_of_criteria (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p)
    (f : Fin p → Multiset ℂ) (hf : ∀ j, ∀ z ∈ f j, z ^ m = 1)
    (heq : ∀ i j, (f i).sum = (f j).sum)
    (hi : ∀ j, (f j).sum ≠ 0)
    (hii : ∀ j, ∀ t ≤ f j, t ≠ 0 → t ≠ f j → t.sum ≠ 0)
    (hiii : ¬ ∃ z : ℂ, ∀ j, ∃ t ≤ f j, t ≠ 0 ∧ t ≠ f j ∧ t.sum = z) :
    IsMinimalVanishing (cdkSum p ζp f) := by
  exact minimal_of_criteria' p m hp hpm hm ζp hζp f hf heq hi hii hiii

/-- P3, "only if" (completeness). A minimal vanishing `∑ ζp^j f_j` with no empty subsidiary
satisfies equal values, (i), (ii) and (iii). `hne` stands in for CDK's top-prime hypothesis. -/
theorem criteria_of_minimal (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp : ℂ) (hζp : IsPrimitiveRoot ζp p)
    (f : Fin p → Multiset ℂ) (hf : ∀ j, ∀ z ∈ f j, z ^ m = 1)
    (hne : ∀ j, f j ≠ 0)
    (hmin : IsMinimalVanishing (cdkSum p ζp f)) :
    (∀ i j, (f i).sum = (f j).sum) ∧
    (∀ j, (f j).sum ≠ 0) ∧
    (∀ j, ∀ t ≤ f j, t ≠ 0 → t ≠ f j → t.sum ≠ 0) ∧
    ¬ ∃ z : ℂ, ∀ j, ∃ t ≤ f j, t ≠ 0 ∧ t ≠ f j ∧ t.sum = z := by
  exact criteria_of_minimal' p m hp hpm hm ζp hζp f hf hne hmin

/-! ## P4: generation (paper 7, Proposition 3), the pure-math pieces -/

/-- P4a, Step 1 (normal form). Every minimal vanishing sum is a rotation of `∑ ζp^j f_j` for a
prime `p ≤ weight`, for EVERY primitive `p`-th root `ζp`, with all terms of every `f j` in
`μ_{m'}`, `m' = primorial (p - 1)` (the product of the primes `< p`), `1 ∈ f₀`, and `f₀` of
least weight (so no `f j` is empty, which is the `hne` of `criteria_of_minimal`). -/
theorem normal_form (s : Multiset ℂ) (hs : IsMinimalVanishing s) :
    ∃ p : ℕ, p.Prime ∧ p ≤ Multiset.card s ∧
      ∀ ζp : ℂ, IsPrimitiveRoot ζp p →
        ∃ f : Fin p → Multiset ℂ,
          (∀ j, ∀ z ∈ f j, z ^ primorial (p - 1) = 1) ∧
          (∀ j : Fin p, (j : ℕ) = 0 →
            (1 : ℂ) ∈ f j ∧ ∀ k, Multiset.card (f j) ≤ Multiset.card (f k)) ∧
          RotEquiv s (cdkSum p ζp f) := by
  exact normal_form' s hs

/-- P4b, Step 3 (splitting a candidate). If `g` has the value of `f₀`, that value is not `0`,
and `g` has no vanishing proper nonempty subsum, then `f₀ - g` splits into minimal vanishing
sums `Yᵢ = Pᵢ - Qᵢ` with the `Pᵢ` partitioning `f₀`, the `Qᵢ` partitioning `g`, and every `Pᵢ`
nonempty (each `Yᵢ` meets `f₀`). The weight bound `card Yᵢ ≤ w - (p - 2) a` and "terms in
`μ_{lcm(2, m')}`" are arithmetic on top of this, done in M3. -/
theorem split_minimal (f₀ g : Multiset ℂ) (hf₀ : IsSorou f₀) (hg : IsSorou g)
    (hval : g.sum = f₀.sum) (hnz : g.sum ≠ 0)
    (hii : ∀ t ≤ g, t ≠ 0 → t ≠ g → t.sum ≠ 0) :
    ∃ L : List (Multiset ℂ × Multiset ℂ),
      (L.map Prod.fst).sum = f₀ ∧ (L.map Prod.snd).sum = g ∧
      ∀ Y ∈ L, Y.1 ≠ 0 ∧ IsMinimalVanishing (Y.1 + Y.2.map (fun x => -x)) := by
  exact split_minimal' f₀ g hf₀ hg hval hnz hii

end VanishingSums
