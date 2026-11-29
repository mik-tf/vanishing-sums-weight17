import Mathlib
import VanishingSums.Search
import VanishingSums.Data.C17

/-!
# Vanishing sums of roots of unity: definitions (Mathlib only)

Definitions only (split from Statement.lean 2026-11-27). Compiles against Mathlib v4.36.0 (fc4f59e5).
The development is complete: every theorem of `Statement.lean` is proved without `sorry`, and
`classes17Packed` is the generated data literal `Data.C17`. See the Reproducibility section of the paper.
Plan: `research/vanishing-sums/lean-plan-2026-11-27.md`.

Definitions follow Christie, Dykema and Klep (arXiv 2008.11268, Section 2) and paper 7
(Section 2): a sum is a finite multiset of complex roots of unity (repeats allowed), weight is
its cardinality, minimal means vanishing with no proper nonempty vanishing subsum, and classes
are taken up to rotation only (Galois conjugates are different classes).

Mathlib names used, with confidence:
* `Multiset`, `Multiset.card`, `Multiset.sum`, `Multiset.map`, `≤` on multisets (sub-multiset),
  coercion `List → Multiset`: sure.
* `IsPrimitiveRoot`: sure.
* `Complex.isPrimitiveRoot_exp`: fairly sure of the name and shape
  `(n : ℕ) (h0 : n ≠ 0) : IsPrimitiveRoot (Complex.exp (2 * Real.pi * I / n)) n`; only used in a
  remark below, not in the main statement.
* `Nat.primorial`: fairly sure it exists (product of primes `≤ n`); we avoid it and write the
  literal `510510` instead, with a proved check lemma (`N17_eq`).
Names defined here (`IsRootOfUnity`, `IsMinimalVanishing`, `RotEquiv`, `ofExps`) are ours, to
keep the statement independent of Mathlib's `rootsOfUnity` subgroup API (units of `ℂ`), which
would add coercions without adding meaning.
-/

namespace VanishingSums

open Complex

/-- `z` is a root of unity: some positive power is `1`. -/
def IsRootOfUnity (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1

/-- A sum of roots of unity ("sorou"): a finite multiset of roots of unity, repeats allowed. -/
def IsSorou (s : Multiset ℂ) : Prop := ∀ z ∈ s, IsRootOfUnity z

/-- Weight = number of terms, counted with multiplicity. -/
def weight (s : Multiset ℂ) : ℕ := Multiset.card s

/-- Minimal vanishing ([CDK, Section 2]; paper 7, Section 2): a nonempty sorou with value 0
such that no proper nonempty sub-multiset has value 0. -/
def IsMinimalVanishing (s : Multiset ℂ) : Prop :=
  IsSorou s ∧ s ≠ 0 ∧ s.sum = 0 ∧
    ∀ t : Multiset ℂ, t ≤ s → t ≠ 0 → t ≠ s → t.sum ≠ 0

/-- Rotation equivalence: `t = z s` termwise for a root of unity `z`. -/
def RotEquiv (s t : Multiset ℂ) : Prop :=
  ∃ z : ℂ, IsRootOfUnity z ∧ t = s.map (fun x => z * x)

/-- The sum with exponent list `l` with respect to a chosen root `ζ`: `∑ ζ ^ k`. -/
def ofExps (ζ : ℂ) (l : List ℕ) : Multiset ℂ := ((l.map fun k => ζ ^ k : List ℂ) : Multiset ℂ)

/-- `N = 2·3·5·7·11·13·17`, the product of the primes `≤ 17`. -/
def N17 : ℕ := 510510

/-- Packed certificate data, GENERATED (`Data/C17.lean`, `cert/gen/mkc17.py`): one natural number per rotation
class, 17 exponents in `[0, N17)` as base `2^19` digits (`N17 < 2^19`), each class in canonical
form (the lexicographically least sorted shift, as in `vsr_exact.py`). Expected length 8260. -/
def classes17Packed : List ℕ := VanishingSums.Data.C17

/- `unpack` (decoding of one packed class, digit `i` = `c / 2^(19 i) % 2^19`) is defined in
`VanishingSums.Search` (core Lean, so the certificate modules need no Mathlib); same name here. -/

def classes17 : List (List ℕ) := classes17Packed.map (unpack 17)

/-- The sum `∑_{j<p} ζp^j f_j` of [CDK, (2)], as a multiset: the subsidiary sums `f j` rotated by
`ζp ^ j` and concatenated. -/
def cdkSum (p : ℕ) (ζp : ℂ) (f : Fin p → Multiset ℂ) : Multiset ℂ :=
  ∑ j : Fin p, (f j).map (fun x => ζp ^ (j : ℕ) * x)

end VanishingSums
