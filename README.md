# A machine-checked proof that the 8260 minimal vanishing sums of roots of unity of weight 17 are complete

Author: Michaël Perreault (Independent researcher, ORCID https://orcid.org/0009-0003-0017-7658)

Version 1.1, 2026-12-20.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24663507.svg)](https://doi.org/10.5281/zenodo.24663507)

A vanishing sum of roots of unity is minimal if no proper nonempty subsum vanishes. Christie, Dykema and Klep [CDK] classify these sums by hand up to weight 16, and list weights 17 to 21 by a floating point search that they call conjectural. The companion paper, "Missing types in the conjectural classification of minimal vanishing sums of roots of unity of weights 17 to 21" (https://doi.org/10.5281/zenodo.24562183), gives an exact search that finds 8260 rotation classes at weight 17, against 8258 from the expansion of their 51 weight 17 types (the total 8260 was reported earlier, provisionally and without proof, in [WDR]; the novelty here is the formal proof). We state in Lean 4 with Mathlib that this list is complete at weight 17: every minimal vanishing sum of weight 17 is a rotation of one of 8260 listed sums, and these are pairwise distinct and minimal. For each weight 2 to 16 the kernel proves the search's list sound and complete; distinctness, and so the exact count, is proved at weight 17 only. The statement weight17_count is proved with the three standard axioms of Lean (Section 2), with no sorry and no native_decide. The proof has three parts. Six reduction statements, from Proposition 2.3 of [CDK], Mann's theorem and Proposition 3 of the companion paper, are proved. A search program written in Lean is proved to implement the companion paper's four steps. The kernel then checks the search against the list in 458 Lean modules, of which 76 are for weight 16 and 194 for weight 17. A full build takes about 6.2 CPU hours (the first of two full builds on 28 November 2026; the second took 5.2), and the largest single module needs 14.45 GiB. We also correct one hypothesis in Lemma 2 of the companion paper, which does not affect its results.

Source: [paper.md](paper.md). Text: CC BY 4.0 ([LICENSE-paper.md](LICENSE-paper.md)). Lean code in `lean/`: MIT ([LICENSE](LICENSE)).

Archive contents: `paper.md` and the PDF; `lean/` (the Lean 4 development, `AxiomCheck.lean`, the lakefile and toolchain pin); `code/` (the comparison scripts of the companion paper and the list of 8260 classes).

## Re-run

See the Reproducibility section of the paper: the pinned Lean toolchain and Mathlib commit, the full builds (about 6.2 CPU hours for the first and 5.2 for the second, largest module 14.45 GiB) and `AxiomCheck.lean`.

## Cite as

Cite as: see [CITATION.cff](CITATION.cff) and the DOI badge.
