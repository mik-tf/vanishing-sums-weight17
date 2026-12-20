---
title: "A machine-checked proof that the 8260 minimal vanishing sums of roots of unity of weight 17 are complete"
description: "We prove in Lean 4 that the 8260 minimal vanishing sums of roots of unity of weight 17, found by an exact search in a companion paper, are the complete list up to rotation, two more than the expansion of the earlier conjectural list. The Lean kernel checks the proof using only the standard axioms, and the archive holds the Lean development of the proof and its build scripts."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Verified vanishing sums of weight 17"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** A vanishing sum of roots of unity is minimal if no proper nonempty subsum vanishes. Christie, Dykema and Klep [CDK] classify these sums by hand up to weight 16, and list weights 17 to 21 by a floating point search that they call conjectural. Our earlier paper [Per26] gives an exact search that finds 8260 rotation classes at weight 17, against 8258 from the expansion of their 51 weight 17 types (computed in [Per26]; the count 8260 at weight 17 was reported earlier, without proof, in [WDR]). We state in Lean 4 with Mathlib that this list is complete at weight 17: every minimal vanishing sum of weight 17 is a rotation of one of 8260 listed sums, and these are pairwise distinct and minimal. For each weight 2 to 16 the kernel proves the search's list sound and complete; distinctness, and so the exact count, is proved at weight 17 only. The statement `weight17_count` is proved with the three standard axioms of Lean (Section 2), with no `sorry` and no `native_decide`. The proof proves six reduction statements (Proposition 2.3 of [CDK], Mann's theorem, Proposition 3 of [Per26]), verifies a Lean search implementing the four steps of [Per26], and checks the list in the kernel; we also correct one hypothesis in Lemma 2 of [Per26] without affecting its results. The contribution lies in kernel-checked certainty at weight 17 and in the first Lean 4 / Mathlib formalization of Mann's theorem and this reduction-and-search architecture.

**Keywords.** Vanishing sums of roots of unity; cyclotomic relations; formal verification; Lean 4; Mathlib.

*Version 1.1, 2026-12-20. DOI: https://doi.org/10.5281/zenodo.24663507. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

A *vanishing sum* is a finite multiset of complex roots of unity with sum $0$. It is *minimal* if no proper nonempty sub-multiset also sums to $0$. Its *weight* is its number of terms. Classes are taken up to rotation, that is multiplication of every term by one root of unity. Galois conjugate sums are different classes.

Mann [Man65] showed that a minimal vanishing sum, rotated to contain $1$, has terms that are roots of unity of squarefree order, with all prime factors at most the weight. Conway and Jones [CJ76] used this to classify the minimal sums of small weight. Poonen and Rubinstein [PR98] classified them through weight 12 (107 classes) to count the intersection points of the diagonals of a regular polygon. Lam and Leung [LL00] determined which weights occur at all. Christie, Dykema and Klep [CDK] gave a hand proof for weights up to 16 (4857 classes in total when their types are written out as sums, the sum of the per-weight counts in Section 3 and in [Per26]; [CDK] list types and give no count of sums) and a computer-generated list of types for weights 17 to 21 (a type is a label attached to a sum and kept under rotation: $R_p$ for the sum of all $p$-th roots of unity, $T_1\oplus\dots\oplus T_k$ for a sum of minimal sums of types $T_i$, and nested labels $(R_p : f_0 : T_1,\dots,T_n)$ for the other minimal sums; [CDK, Definition 2.4]), which they label conjectural and note is computed in floating point and not verified.

In our earlier paper [Per26] we gave an exact search, built only from Mann's theorem and Proposition 2.3 of [CDK], that reproduces the sums of weights 2 to 16 and finds 8260 classes at weight 17 where the expansion of the 51 weight 17 types of [CDK] gives 8258 (computed in [Per26]). [WDR] reported 8260 at weight 17 earlier, as provisional and unproved; the contribution here is the proof. [Per26] is a computation, and its code is checked only by comparison with other code. This paper replaces that trust by a proof checked by the Lean kernel: exact count at weight 17, soundness and completeness of the search at every smaller weight.

**Result.** `weight17_count` has a proof checked by the Lean kernel (`lean/VanishingSums/Statement.lean`). There are exactly 8260 rotation classes of minimal vanishing sums of weight 17. A search of Mathlib (commit fc4f59e), public Lean, Rocq and Isabelle code on GitHub (30 November 2026) and the Lean Zulip archive (to 25 October 2026) found no formalised classification of minimal vanishing sums and no form of Mann's theorem (Section 6).

**Contents.** Section 2 quotes the Lean statement and says what a reader must trust. Section 3 gives the architecture. Section 4 corrects [Per26]. Section 5 gives the build and its cost. Section 6 is prior work. Section 7 gives concluding remarks. Section 8 gives code and data.

# The formal statement {#sec.statement}

This section quotes the Lean statement of the result and says what a reader must trust; it uses only Mathlib. The definitions (file `Defs.lean`) are the following.

```lean
def IsRootOfUnity (z : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ z ^ n = 1
def IsSorou (s : Multiset ℂ) : Prop :=
  ∀ z ∈ s, IsRootOfUnity z
def weight (s : Multiset ℂ) : ℕ := Multiset.card s

def IsMinimalVanishing (s : Multiset ℂ) : Prop :=
  IsSorou s ∧ s ≠ 0 ∧ s.sum = 0 ∧
    ∀ t : Multiset ℂ, t ≤ s → t ≠ 0 → t ≠ s → t.sum ≠ 0

def RotEquiv (s t : Multiset ℂ) : Prop :=
  ∃ z : ℂ, IsRootOfUnity z ∧ t = s.map (fun x => z * x)

def ofExps (ζ : ℂ) (l : List ℕ) : Multiset ℂ :=
  ((l.map fun k => ζ ^ k : List ℂ) : Multiset ℂ)
def N17 : ℕ := 510510
```

Here `N17`, written $N_{17}$ below, is $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17$. The list of classes is stored as packed naturals, one per class, with 17 exponents in $[0, N_{17})$ written as base $2^{19}$ digits, each class in canonical form (of the sorted exponent lists of all its rotations, the lexicographically least). `classes17` is the decoded list. The list is the data module `Data.C17` and is published with the code. SHA-256 of `classes17.txt` (one class per line, as written by `code/sha_check.py`): 20bfffc66e5b87e2248ebe9424b7e248 a1f6ea40ecdb13684f0b3af6c426e689.

The headline theorem is the following. It does not mention the data.

```lean
theorem weight17_count :
    ∃ L : List (Multiset ℂ), L.length = 8260 ∧
      (∀ s ∈ L, IsMinimalVanishing s ∧ weight s = 17) ∧
      L.Pairwise (fun s t => ¬ RotEquiv s t) ∧
      ∀ s : Multiset ℂ,
        IsMinimalVanishing s → weight s = 17 →
        ∃ t ∈ L, RotEquiv t s
```

In words, the headline theorem reads as follows.

```{=latex}
\begin{theorem}\label{thm:weight17}
Up to rotation by a root of unity, there are exactly 8260 minimal vanishing sums of roots of unity of weight 17: a list of 8260 such sums exists, each of weight 17, no two rotations of one another, and every minimal vanishing sum of weight 17 is a rotation of one of them.
\end{theorem}
```

<!-- statement
id: T1
label: PROVED
-->

**Proof of Theorem 1.** The proof combines four data theorems, stated for every primitive $N_{17}$-th root of unity `ζ` (the proof never uses which one).

```lean
theorem classes17_length : classes17.length = 8260
theorem classes17_sound (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N17) :
    ∀ l ∈ classes17, IsMinimalVanishing (ofExps ζ l) ∧
      weight (ofExps ζ l) = 17
theorem classes17_distinct (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N17) :
    classes17.Pairwise
      (fun l l' => ¬ RotEquiv (ofExps ζ l) (ofExps ζ l'))
theorem classes17_complete (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N17) :
    ∀ s : Multiset ℂ,
      IsMinimalVanishing s → weight s = 17 →
      ∃ l ∈ classes17, RotEquiv (ofExps ζ l) s
```

`weight17_count` is derived from these four in `Statement.lean`. The frozen statement is `lean/VanishingSums/Statement.lean`, and the reader's axiom check is `lean/AxiomCheck.lean`. `#print axioms` after each of the two full builds: `weight17_count`, `classes17_sound`, `classes17_distinct`, `classes17_complete`, `mann_reduction` and `cdk_prop23_vanish` use [propext, Classical.choice, Quot.sound]; `classes17_weight` uses [propext, Quot.sound]; `N17_eq` and `classes17_length` use [propext]. No `sorryAx`, no `native_decide`.

**What a reader must trust.** The Lean kernel; Lean and Mathlib at the versions of Section 5; the definitions in `Defs.lean` (quoted above) and the statements in `Statement.lean`; and the output of `#print axioms` in `AxiomCheck.lean`. The generator, the Python search and the generated modules need no trust, because the kernel checks the result. The SHA-256 and the comparison with the list of [Per26] are checks for the reader, outside the kernel; `weight17_count` does not depend on them.

**What the statement does and does not say.** The completeness part ranges over all multisets of complex roots of unity, of any order, not only over $\mu_{510510}$ ($\mu_n$ is the group of $n$-th roots of unity). The count is of classes, not of the types of [CDK]: a type does not fix a sum up to rotation, a sum can carry several type labels, and labels of the non-minimal parts of a sum are not canonical. The number of types at weight 17, 53 (the 51 of [CDK] and the two found in [Per26]), is computed outside Lean in [Per26] and is not part of the theorem. As a check that the definitions are not vacuous, the file `Sanity.lean` proves that $\{1,\omega,\omega^2\}$ with $\omega=e^{2\pi i/3}$ is minimal vanishing, that $\{1,-1,1,-1\}$ vanishes without being minimal, and the file `Weight4.lean` proves that no minimal vanishing sum of weight 4 exists.

# Proof architecture {#sec.proof}

The proof has a pure mathematics part, a verified search, and a kernel certificate. We follow [CDK, Section 2] and Section 3 of [Per26].

## Reduction lemmas {#sec.reduction}

Six statements are proved.

- **P1** ([CDK, Proposition 2.3], linear core). Write $\zeta_n$ for a primitive $n$-th root of unity, and call the sum of the elements of a multiset its *value*. For a prime $p$ not dividing $m$, and $x_0,\dots,x_{p-1}$ in the ring generated by a primitive $m$-th root of unity, $\sum_j \zeta_p^j x_j = 0$ if and only if all $x_j$ are equal. The route is the degree $p-1$ of $\mathbb{Q}(\zeta_{pm})$ over $\mathbb{Q}(\zeta_m)$, from irreducibility of cyclotomic polynomials, the finrank of a cyclotomic extension, multiplicativity of $\varphi$ and the tower law. (File `Reduction.lean`, theorem `cdk_prop23_vanish`.)
- **P2** (Mann's reduction). A minimal vanishing sum containing $1$ has all terms in $\mu_n$ for a squarefree $n$ whose primes are at most the weight. At weight 17 every minimal sum is then a rotation of one in $\mu_{510510}$. (`mann_reduction`.)
- **P3a, P3b** ([CDK, Proposition 2.3] (i) to (iii)). Write the sum as $\sum_{j<p}\zeta_p^j f_j$ with all $f_j$ in $\mu_m$, $p\nmid m$. P3a (`minimal_of_criteria`): if all $f_j$ have the same value, that value is nonzero (i), no $f_j$ has a vanishing proper nonempty subsum (ii), and there is no common value $z$ that a proper nonempty subsum of every $f_j$ attains (iii), then the sum is minimal vanishing. P3b (`criteria_of_minimal`): the converse, assuming every $f_j$ is nonempty.
- **P4a, P4b** ([Per26], Proposition 3). P4a (`normal_form`): every minimal vanishing sum of weight $w$ is a rotation of $\sum_{j<p}\zeta_p^j f_j$ for a prime $p\le w$, with $f_j$ in $\mu_{m'}$ where $m'$ is the product of the primes below $p$, $1\in f_0$, and $f_0$ of least weight, so that no $f_j$ is empty. P4b (`split_minimal`): if $g$ has the value of $f_0$, that value is nonzero and $g$ has no vanishing proper nonempty subsum, then $f_0-g$ splits into minimal vanishing sums $Y_i=P_i-Q_i$, the $P_i$ partitioning $f_0$, the $Q_i$ partitioning $g$, each $P_i$ nonempty.

P3b needs the hypothesis that every $f_j$ is nonempty. This is where [Per26] needed a correction (Section 4).

## The verified search {#sec.search}

The search of [Per26] (Steps 1 to 4) is written as a computable Lean function on exponents modulo $N_{17}$, using sorted lists as multisets, structural recursion and fuel only, so that the kernel can unfold it. Values are integer vectors in the tensor basis $\prod_q\zeta_q^{c_q}$, $0\le c_q\le q-2$, of $\mathbb{Z}[\zeta_{m'}]$ (dimension $\varphi(m')=1,2,8,48,480$ for $p=3,5,7,11,13$), where $\zeta_q^{q-1}$ is written as $(-1,\dots,-1)$. The representation is canonical, so "value zero" is "all entries zero" and criterion (iii) is a plain intersection of vectors. For $p=17$ the only sum is $R_{17}$, the sum of all seventeen 17th roots of unity.

Running this function in Lean's evaluator (outside the kernel) gives the class counts at weights 2 to 17 (1, 1, 0, 1, 1, 3, 3, 4, 6, 18, 69, 220, 518, 1126, 2886, 8260: 4857 classes for weights 2 to 16 and 13,117 in all) and 35,838 accepted tuples at weight 17 (tuples $(f_0,\dots,f_{p-1})$ that pass criteria (i) to (iii)). Through weight 12 they sum to 107, as in [PR98]; through weight 16 they are the per-weight counts that [Per26] obtains by expanding the types listed in [CDK]; [WDR] also reports counts to weight 16 (we did not recheck them). For each weight 2 to 16 the kernel proves the list sound and complete (`cert_2` to `cert_16`); pairwise non-equivalence, and so the exact count, is proved at weight 17 only, so the counts below weight 17 are those of the evaluator run. The correctness theorems are the following.

| Id | Statement |
|--|------------------------|
| S1 | tensor vectors are faithful: for squarefree $m'$ the vector of a sum is zero if and only if the sum is zero (P1, prime by prime, with the Chinese remainder theorem) |
| S2 | the table of subsum values is exactly the set of values of sub-multisets, so the Boolean tests are (ii) and (iii) |
| S3 | the canonical form is a rotation, is invariant under rotation, and two lists are rotation equivalent if and only if their canonical forms are equal |
| S4 | the sort and deduplication output is strictly ordered by key and keeps every key |
| S5 | soundness of each emitted tuple (from P3a, S1, S2) |
| S6 | enumeration completeness: the combination, set partition, product and tuple enumerators list every candidate (combinations with repeats, set partitions, products, splitting a range into chunks that tile it) |
| S7 | completeness of the search at weight $w$ from completeness at lower weights (P4a, P4b, P3b, S3, S6) |
| S8 | glue: `classes17_sound`, `classes17_distinct`, `classes17_complete`, `classes17_length` from S3 to S7 and the kernel checks |

: Correctness theorems S1 to S8 proved in Lean for the verified search and certificate glue.

All eight are proved. The main theorem of the search: if the list for each weight $c<w$ contains a rotation of every minimal vanishing sum of weight $c$, and all its elements are minimal vanishing, then the output of the search at weight $w$ is minimal vanishing, in canonical form, and contains a rotation of every minimal vanishing sum of weight $w$. Induction from weight 2 to 17 then gives the four data theorems.

## The kernel certificate {#sec.cert}

Completeness has no short witness, so the enumeration runs inside the kernel: the certificate checks, for each weight $w$, the closed equation "search at weight $w$ from the literal list of lower classes equals the literal list of weight $w$", by `decide +kernel`, never `native_decide`. Each weight is a separate module and uses the literal list of the lower weights as input. The certificate adds three things that make the kernel's work smaller and checkable.

- **Rotation hints.** For each accepted tuple the data gives the shift that puts it in canonical form, so the kernel does one shift, one sort and one packed comparison per tuple instead of canonicalising by all shifts. Without hints, canonicalisation (with the sort) is about three quarters of the kernel's work, measured once in the design phase.
- **Canonical forms.** Each listed class equals its own canonical form (this gives distinctness).
- **Coverage.** The sorted, deduplicated keys of all accepted tuples equal the packed list (completeness of the list and, with generation soundness, its soundness in one check).

Memory is the binding limit. The kernel's caches grow by about 80 to 100 MB per kernel second inside one declaration, so the design limit was about 100 kernel seconds per piece, under a planned cap of 12 GB (about 11.2 GiB), which the largest modules exceeded (Section 5). The search is therefore split into pieces by (prime, $a$, block of $f_0$, range of positions in the list of candidates for $f_1$, the next block after $f_0$; a piece may fix the first few choices and cut the next candidate list instead), where $a=|f_0|$. That the pieces cover the whole search is proved from the partition of the ranges.

**Size.** The certificate is 458 Lean files in `lean/cert/VSCert` (most of them generated), 13.0 MB in all. Weights 16 and 17 are 76 and 194 of the files and 11.1 MB. A full build takes about 6.2 CPU hours (the first full build of 28 November 2026; the second, the same day, took 5.2), and the largest single module needs 14.45 GiB (`VSCert.Final`, both builds). Section 5 gives the cost per weight.

| Weight | Classes | Accepted tuples |
|---|---|---|
| 13 | 220 | 998 |
| 14 | 518 | 2146 |
| 15 | 1126 | 4476 |
| 16 | 2886 | 11970 |
| 17 | 8260 | 35838 |

: Class counts for weights 13 to 17 and accepted tuples from the evaluator run.

Class and tuple counts above are those of the evaluator run. The class count at weight 17 is a kernel theorem; below weight 17 the lists are certified sound and complete without kernel distinctness, and the tuple counts are not formal theorems.

# A correction to [Per26] {#sec.erratum}

Lemma 2 of [Per26] in its versions 1.0 to 1.0.2 is wrong in its "only if" half: it omits a hypothesis it needs. The corrected statement is as follows. In the notation of P3a (Section 3), for a prime $p$ and $m$ with $p\nmid m$, if $\sum_{j<p}\zeta_p^j f_j$ is minimal vanishing, the "only if" half of the criteria holds when $p$ divides the order of the sum (the least common multiple of the orders of its terms) and is its largest prime factor ([CDK, Proposition 2.3]) or when every $f_j$ is nonempty; without either it fails. For $p=3$, $m=2$, $f_0=\{1,-1\}$ and $f_1=f_2=\emptyset$, the sum $\{1,-1\}$ is minimal vanishing, but $f_0$ has value $0$ and the other $f_j$ are empty, so the stated criteria fail. Here the order of the sum is 2, so $p=3$ does not divide it.

The Lean proof does not use the published Lemma 2: the "only if" direction is `criteria_of_minimal` (P3b), which assumes every $f_j$ is nonempty, and it is applied only to the normal form `normal_form` (P4a), which supplies that. Nothing else in [Per26] changes. The search and Proposition 3 of [Per26] are not affected, because the normal form of Proposition 3 gives every $f_j$ nonempty. In the Lean statements here, the hypothesis is `∀ j, f j ≠ 0` (P3b above). [Per26] states the corrected lemma from its version 1.0.3 and records the correction in its version 1.0.4 (2026-11-29). We cite [Per26] at its concept DOI, <https://doi.org/10.5281/zenodo.24562183> (all versions), and the version read for this paper is 1.0.2, <https://doi.org/10.5281/zenodo.24577538>.

# Reproducibility {#sec.repro}

This section says how to rebuild the proof and rerun the checks, and what they cost.

**Versions.** Lean v4.36.0 (`lean-toolchain`) and Mathlib v4.36.0, revision `fc4f59e5` (`lakefile.lean`, `lake-manifest.json`). The first fetch of Mathlib and the toolchain takes about 11 GiB of disk.

**Rebuild.** The `lean/` folder of the archive holds the Lean sources of the two trees that were built (Full build, below), without their generator pieces and experiments. Of the 593 files compared per built tree (every `.lean` file, `lake-manifest.json` and `lean-toolchain`; the SHA-256 of each was compared with the same file of the archive), 491 are in the archive; 465 of them equal it byte for byte in each tree, and the other 26 are `lakefile.lean`, which differs by two library lines (for the comparator check, a re-check of the headline theorem and the four data theorems by two kernels) and one comment line, and 25 `.lean` files that differ in comments only: with comments removed they equal the built trees, as `lean/tools/strip_proof.tsv` shows. The archive adds the comparator check's files `Challenge.lean`, `Solution.lean`, `comparator.json`, `gen_challenge.py` and `COMPARATOR.md`; compared with the first tree it also adds the per-batch table of the first build, `lean/cert/results-full-build.tsv`, which the second tree already holds. It leaves out the 102 `.lean` files of `cert/pieces` and `experiments`, which are not a default build target and which the proof does not import. None of the added files is a default build target. With Mathlib's cache present, run `lake build` in that `lean/` folder. It builds the whole certificate, because `Statement` is a default root and imports `VSCert.Final`: about 6.2 CPU hours in the first build and 5.2 in the second, and a reader needs 15 GiB of memory per Lean process (the largest module, `VSCert.Final`, peaked at 14.45 GiB in both builds). Run few processes at a time. Then `lake env lean AxiomCheck.lean` prints the axioms of Section 2. The generator that writes the modules and the packed list is in `lean/cert/gen` of the archive; it runs to weight 17 in 612.8 s.

**Full build.** A build of the default targets, run as 198 `lake build` commands, finished without error in 6 h 0 min wall (the first of the two full builds of 28 November 2026, 04:02 to 10:02 UTC; one module, `VanishingSums.Search`, was already built when it started). Total CPU 18936.5 s user + 3502.9 s sys (about 6.2 CPU hours; the second full build, 15:14 to 20:11 UTC, took about 5.2) over 198 build batches: the `VanishingSums` modules 740.7 s, `VSCert` W2 to W17 21216 s, final glue and `Statement` 482.6 s (user + sys). Per batch: `lean/cert/results-full-build.tsv`.

**Comparison with [Per26].** This is a check outside the kernel. From the archive's `code/` folder (its `lean/` folder sits beside it): `python3 -I sha_check.py` renders `classes17.txt` from the Lean data module `Data.C17` and checks its SHA-256 against the value of Section 2. To compare with [Per26] as well, first run `python3 -I vsr_exact.py 17 w17.json` (about 13 s), then `python3 -I sha_check.py w17.json`; it exits nonzero on any mismatch. Both lists have the SHA-256 of Section 2.

**Cost.** One row per weight, each from a separate `lake build VSCert.W<w>` on that weight's modules, so the Mathlib import is repeated in each row. Weights 2 and 4 were not timed on their own (weight 4 has no class). Wall times are upper bounds, since other jobs ran on the machine.

| Weight | CPU s (user + sys) | Wall time (h:)m:s | Peak RSS GiB |
|---|---|---|---|
| 3 | 39.1 + 15.7 | 0:46 | 6.6 |
| 5 | 146.6 + 68.9 | 1:34 | 6.6 |
| 6 | 85.4 + 37.8 | 1:06 | 6.6 |
| 7 | 86.2 + 38.3 | 1:09 | 6.6 |
| 8 | 87.0 + 36.9 | 1:09 | 6.6 |
| 9 | 85.3 + 36.6 | 1:06 | 6.6 |
| 10 | 88.5 + 37.4 | 1:09 | 6.7 |
| 11 | 96.1 + 37.7 | 1:11 | 6.8 |
| 12 | 134.4 + 45.4 | 1:23 | 7.5 |
| 13 | 242.6 + 56.4 | 2:07 | 9.5 |
| 14 | 617.5 + 103.3 | 4:31 | 10.5 |
| 15 | 947.8 + 154.7 | 6:29 | 11.6 |
| 16 | 3088.0 + 424.0 | 56:03 | 11.9 |
| 17 | 11055.7 + 1248.3 | 3:19:23 | 13.2 |

: Per-weight standalone build cost (CPU seconds, wall-clock upper bound, and peak resident memory) for VSCert modules at weights 3 and 5 to 17.

The rows sum to 19,142 CPU seconds (about 5.3 CPU hours). They cover each weight on its own and do not add up to the 6.2 CPU hours of the first full build, which includes the `VanishingSums` modules and the final modules. The two figures cover different runs and were not reconciled.

# Prior work {#sec.prior}

The closest related work is the Zenodo record of Ward, Daugherty and Ryan [WDR]. It is informal (no machine checking, and its authors state that no independent review was made), and gives counts of minimal sums up to rotation to weight 16 and restricted conductor-210 enumerations to weight 27 (at weight 17 the part of conductor exactly 210 was also enumerated in full by a second implementation), and reports 8260 at weight 17 as provisional (Section 1).

**Prior art.** Searches of the sources below, run on 2026-11-28 (Mathlib, the Archive of Formal Proofs, GitHub code, the papers citing [CDK]) and on 2026-11-30 (Mathlib commit fc4f59e, GitHub code, the arXiv API, the Lean Zulip archive to 25 October 2026), found no classification of minimal vanishing sums at any weight and no form of Mann's theorem formalised in a proof assistant.

**Sources.** The sources were Mathlib (the pinned revision and the master of 2026-11-28), the Archive of Formal Proofs (topic lists, entry names and a full-text search of a development mirror, not the abstracts of all entries), public GitHub code in Lean, Isabelle and Rocq, web searches for MathComp, HOL Light and Metamath, the papers citing [CDK] (abstracts; full text not consulted), and, for the search of 2026-11-30, the arXiv API and the Lean Zulip archive. Two of the citing papers repeat the list of [CDK] to weights 20 and 21 as known.

**Related Lean uses.** Two small Lean uses of vanishing sums exist and are not classifications: the vanishing sums of $p$-th roots of unity, $p$ prime, in a Lean proof [Zbl26] of Butson's divisibility theorem [But62], and a finiteness statement on minimal vanishing subsums of sums of characters of a finitely generated group [Bal26], derived there from the unit equation theorem of Evertse, Schlickewei and Schmidt [ESS02] in a qualitative form for such groups; the statement gives no bound, in terms of the weight, on the orders of its roots of unity.

**Mathlib.** Complementary work is under way: the open Mathlib pull request 38606 [ML38606] prepares the library for a formalisation of the structure theorem of Lam and Leung [LL00] on vanishing sums, which says which weights occur. Our result is of a different kind, the complete list of minimal classes at one weight, and the two fit together.

A search of the public Lean Zulip archive (every topic, messages to 25 October 2026) for vanishing sums, sums of roots of unity, Mann's theorem, Lam and Leung, Christie and Dykema, and the weight 17 count found no earlier formalisation or discussion of this classification. We make no priority claim. The contribution is the formal proof, not the count.

Related but different work: proof complexity of vanishing sums as a knapsack generalisation, Bonacina, Galesi and Lauria [BGL23], with no proof assistant.

# Concluding remarks {#sec.concluding}

This work establishes formal certainty for the classification of minimal vanishing sums of roots of unity of weight 17. The headline theorem `weight17_count` in Lean 4 and Mathlib proves that there are exactly 8260 rotation classes, extending the hand-proved classification up to weight 16 of [CDK] by a single weight. This result certifies the count previously reported provisionally without proof in [WDR] and obtained via an unverified exact search in [Per26], replacing trust in search code with a kernel-checked proof using only the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`, with no `sorry` and no `native_decide`). The mathematical contribution lies in formal certainty for the complete weight-17 enumeration, complementing the structural reduction of Mann's theorem with a kernel-checked classification.

The formal-methods contributions and trust boundary are strictly defined. We provide the first Lean 4 / Mathlib formalization of Mann's theorem (`mann_reduction`) and [CDK, Proposition 2.3], a completeness statement ranging over all complex roots of unity rather than only $\mu_{510510}$, and a kernel-scale certification architecture combining rotation hints, piece splitting across 458 modules, and a proved partition cover. For weights 2 to 16, the kernel certifies soundness and completeness of the search lists (`cert_2` to `cert_16`) without proving pairwise distinctness; exact distinctness and count are kernel theorems at weight 17 only. The weight 18 to 21 enumerations of [Per26] lie outside this formalization.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/vanishing-sums-weight17 (DOI: 10.5281/zenodo.24663507): the Lean tree in `lean/` (generator in `lean/cert/gen`) and the comparison scripts with `classes17.txt` in `code/`. SHA-256 of `classes17.txt`: the value of Section 2. `code/sha_check.py` decodes the list from the Lean data module, computes the full SHA-256 and checks it against the value of Section 2; given the output of `vsr_exact.py`, it also compares the list with that of [Per26] (Section 5, Comparison with [Per26]). Licence: MIT for the code, CC BY 4.0 for the text and data.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Christie, Dykema and Klep, whose paper *Classifying minimal vanishing sums of roots of unity* [CDK] is the starting point of the classification method used here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) was used in November and December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

[Bal26] balancedscorpion, "Theorem A.1 on crystalline measures", GitHub repository balancedscorpion/lev-olevskii-lattice-cover, commit f78b7d12876f95be3bce8b37ee57684d51b21d9c (2026-11-22), accessed 2026-12-02, https://github.com/balancedscorpion/lev-olevskii-lattice-cover

[BGL23] I. Bonacina, N. Galesi, M. Lauria, "On vanishing sums of roots of unity in polynomial calculus and sum-of-squares", computational complexity 32 (2023), no. 2, article 12, https://doi.org/10.1007/s00037-023-00242-z.

[But62] A. T. Butson, "Generalized Hadamard matrices", Proc. Amer. Math. Soc. 13 (1962), 894-898. https://doi.org/10.1090/S0002-9939-1962-0142557-0

[CDK] L. Christie, K. J. Dykema, I. Klep, "Classifying minimal vanishing sums of roots of unity", arXiv:2008.11268 (v2, December 2025). https://doi.org/10.48550/arXiv.2008.11268

[CJ76] J. H. Conway, A. J. Jones, "Trigonometric Diophantine equations (On vanishing sums of roots of unity)", Acta Arith. 30 (1976), 229-240. https://doi.org/10.4064/aa-30-3-229-240

[ESS02] J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, "Linear equations in variables which lie in a multiplicative group", Ann. of Math. 155 (2002), 807-836. https://doi.org/10.2307/3062133

[LL00] T. Y. Lam, K. H. Leung, "On vanishing sums for roots of unity", J. Algebra 224 (2000), 91-109. https://doi.org/10.1006/jabr.1999.8089

[Man65] H. B. Mann, "On linear relations between roots of unity", Mathematika 12 (1965), 107-117, https://doi.org/10.1112/S0025579300005210.

[ML38606] Mathlib contributors, "feat: preparation for Vanishing Sum of Roots of Unity", mathlib4 PR 38606 (opened 2026-04-28, open on 2026-11-28). https://github.com/leanprover-community/mathlib4/pull/38606

[Per26] M. Perreault, 2026, "Missing types in the conjectural classification of minimal vanishing sums of roots of unity of weights 17 to 21", Zenodo, concept DOI https://doi.org/10.5281/zenodo.24562183, version 1.0.2 https://doi.org/10.5281/zenodo.24577538.

[PR98] B. Poonen, M. Rubinstein, "The number of intersection points made by the diagonals of a regular polygon", SIAM J. Discrete Math. 11 (1998), 135-156; arXiv:math/9508209. https://doi.org/10.1137/S0895480195281246

[WDR] G. J. Ward, B. W. Daugherty, S. M. Ryan, "Minimal vanishing sums of roots of unity: counts to weight 16, restricted conductor-210 enumerations to weight 27, rational dimension up to seventeen, and bonds of $K_{p,q}$ for the minimal sums of 2pq-th roots", Zenodo, version 1.5, 2026-10-26, https://doi.org/10.5281/zenodo.23667665 (concept DOI https://doi.org/10.5281/zenodo.23483793).

[Zbl26] zblore, "Butson's prime divisibility theorem, in Lean", GitHub repository zblore/butson-hadamard-lean, commit fc604cc55d9e4b70ac409469c5c13032f7f3888b (2026-11-23), accessed 2026-12-02, https://github.com/zblore/butson-hadamard-lean

# Version history {#sec.history .unnumbered}

**Version 1.1 (20 December 2026).** Added the canonical Page-1 author/ORCID line and Version/DOI metadata line, Pandoc captions for all three tables, and a Concluding remarks section stating the mathematical scope, formal-methods contributions, and exact formalization boundary explicitly; rebuilt the PDF. No Lean file, theorem statement, proof, or class count changes.

**Version 1.0.5 (5 December 2026).** Two statements about the work of others are corrected. The number 4857: version 1.0.4 gave it in the introduction beside the hand proof of [CDK] for weights up to 16, as if [CDK] had counted 4857 classes; [CDK] list types and give no count of sums, and 4857 is the total of the per-weight counts that [Per26] obtains by writing those types out as sums, which the evaluator run of Section 3 gives again. The per-weight counts through weight 16: version 1.0.4 called them the counts of the list of [CDK] as reproduced in [Per26]; they are the counts that [Per26] obtains by expanding the types listed in [CDK]. Both sentences now say so. Version 1.0.3 was not published on its own: the public versions are 1.0, 1.0.1, 1.0.2 and 1.0.4, and the changes listed under version 1.0.3 first became public with version 1.0.4. No mathematical result and no class count changes.

**Version 1.0.4 (2 December 2026).** Three statements about the work of others are corrected. The correction of Lemma 2 of [Per26]: versions 1.0 to 1.0.3 said that it is owed to [Per26] at its next release, but [Per26] had stated the corrected lemma in its version 1.0.3 and recorded the correction in its version 1.0.4 (2026-11-29), earlier the same day as version 1.0, and the section "A correction to [Per26]" now says that [Per26] carries it. The number 8258: versions 1.0 to 1.0.3 said that the list of [CDK] has 8258 rotation classes at weight 17, but [CDK] list 51 types at weight 17 and give no count of sums; 8258 is the number of rotation classes that [Per26] obtains by expanding those 51 types (computed in [Per26], section "Weight 17"), and the abstract and the introduction now say so. The method of [WDR]: versions 1.0 to 1.0.3 said only that [WDR] gives restricted conductor-210 enumerations to weight 27, and did not say that at weight 17 [WDR] also enumerated the part of conductor exactly 210 in full by a second implementation; the section "Prior work" now says it. No mathematical result and no class count changes.

**Version 1.0.3 (2 December 2026).** This version corrects five statements of version 1.0.2. (a) Version 1.0.2 called the first full build a clean `lake build` of the whole tree; it was 198 `lake build` commands of the default targets, with one module, `VanishingSums.Search`, already built. (b) The run time of the exact search script `vsr_exact.py 17` is corrected from about 5 s to about 13 s. (c) The memory figures: about 100 kernel seconds per piece was a design limit under a planned 12 GB cap that the largest modules exceeded, and the caches grow by 80 to 100 MB per kernel second, not 90 MB. (d) The explanation that the full build shares the Mathlib import, given for the difference between the per-weight times and the full build, is withdrawn. (e) Version 1.0.2 said that the archive's Lean sources equal the built tree apart from the differences it listed; the archive leaves out the 102 `.lean` files of the generator pieces and experiments, which the proof does not import. Prior work: the mention of a third Lean use of vanishing sums in "Prior work", one explicit vanishing sum of 210th roots checked by `decide`, is dropped, since no public source was found for it, and the count now reads two; the other two uses are now cited, the Lean proof of Butson's prime divisibility theorem [Zbl26] with Butson's paper [But62], and a Lean development on unit equations [Bal26]. Wording: a type and the comparator check are defined where they first appear; the description of the two full builds (6.2 CPU hours for the first, 5.2 for the second), of the largest module (14.45 GiB) and the share of canonicalisation in the kernel's work are made precise, and a sentence says that the two build figures cover different runs and were not reconciled; the missing-types paper is cited as [Per26]. No mathematical result and no class count changes.

**Version 1.0.2 (30 November 2026).** Corrects the sentence on the forum search (a wrong topic count is removed) and gives the prior-art search sentences with their dates. No result or count changes.

**Version 1.0.1 (29 November 2026).** The DOI is added.

**Version 1.0 (29 November 2026).** First version.
