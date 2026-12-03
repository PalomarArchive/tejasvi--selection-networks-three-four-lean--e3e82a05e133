# Exact sizes of networks that select the three or four largest of n elements, in Lean

This repository contains Lean 4 proofs, using only Lean's core library, of the results on selection networks that are
listed as proved in Lean by the kernel alone in Table 4 of the paper *Exact sizes of networks that select the three or
four largest of n elements*, version 2 ([doi:10.5281/zenodo.23801189](https://doi.org/10.5281/zenodo.23801189);
concept DOI of all versions [10.5281/zenodo.23783463](https://doi.org/10.5281/zenodo.23783463)).

A comparator network on the lines `0, …, n − 1` is a sequence of comparators `[i:j]` with `i < j`; each puts the
smaller of its two values on line `i` and the larger on line `j`. The network is a `(t, n)`-selector if, for every
input, the `t` largest values end on the lines `n − t, …, n − 1`, in some order; `Û_t(n)` is the least number of
comparators in a `(t, n)`-selector (Knuth, *The Art of Computer Programming*, vol. 3, Section 5.3.4). Alekseev proved
`Û_t(n) ≥ (n − t)⌈lg(t + 1)⌉` in 1969. For `t = 3`, Yao proved `2n − 6 + ⌈lg⌈n/3⌉⌉ ≤ Û_3(n) ≤ 2n − 5 + ⌊lg(n − 3)⌋`
and listed the exact value as open; for `t = 4`, Knuth's exercise 5.3.4–20, in its 2003 form, asks to prove
`Û_4(n) ≤ 3n − 10` for `n ≥ 6`. The compared theorems, all in the namespace `LTP.Select`, are:

- **Lemma 1.4**, the step lemma (`step`, `lower_step`). For `t ≥ 2` and `n ≥ t + 1`, every `(t, n)`-selector yields a
  `(t, n − 1)`-selector with at least two fewer comparators, so `Û_t(n) ≥ Û_t(n − 1) + 2`.
- **Theorem 1.1 for `4 ≤ n ≤ 10`** (`U3_le10`): `Û_3(n) = 2n − 5 + ⌊lg(n − 3)⌋`. For `4 ≤ n ≤ 18`, some
  `(3, n)`-selector has `2n − 5 + ⌊lg(n − 3)⌋` comparators (`U3_upper_exists`; the selectors are Yao's networks); this
  is the upper bound of Theorem 1.1.
- **Theorem 1.3 for `n = 6, 7`** (`U4_le7`): `Û_4(n) = 3n − 10`. For `6 ≤ n ≤ 12`, some `(4, n)`-selector has `3n − 10`
  comparators (`U4_upper_exists`); this is the upper bound of Theorem 1.3.
- **Theorem A** (`select_lower_pow2`). For `t = 2^k` with `k ≥ 2`, `Û_t(n) ≥ (k + 1)(n − t) + k − 1` for every
  `n ≥ t + 1`; in particular `Û_4(n) ≥ 3n − 11` for `n ≥ 5` (`U4_lower_3n_sub_11`, the bound of Corollary 5.7) and
  `Û_8(n) ≥ 4n − 30` for `n ≥ 9` (`U8_lower_4n_sub_30`).
- **Theorem B** (`select_lower_pow2_band`). For `t = 2^k` with `k ≥ 4`, `Û_t(n) ≥ (k + 1)(n − t) + 2k − 5` for every
  `n ≥ t + 1`; in particular `Û_64(n) ≥ 7n − 441` for `n ≥ 65` (`U64_lower_7n_sub_441`).
- **The second bound of Corollary D** (`select_lower_general`, `select_lower_general_band`). For `t ≥ 2`,
  `k = ⌊lg t⌋` and `n ≥ t + 1`, the bound is `Û_t(n) ≥ (n − t)(k + 1) + t − 2^k + k − 1 + max(0, k − 4)`.
  `select_lower_general` proves it without the term `max(0, k − 4)` for every `k ≥ 1`, which is the bound itself for
  `k ≤ 4`, and `select_lower_general_band` proves it with `2k − 5 = k − 1 + (k − 4)` in place of `k − 1` for `k ≥ 4`.
- **Remark 5.8** (`select_lower_classes`). For `n ≥ t + 1`, `Û_t(n) ≥ (n − t)⌈lg(t + 1)⌉ + J` whenever
  `3 · 2^J ≤ 2t`; for `t ≥ 2` the largest such `J` is `⌊lg(2t/3)⌋`. The case `J = 1` is `select_lower_alek_succ`:
  `Û_t(n) ≥ (n − t)⌈lg(t + 1)⌉ + 1` for `t ≥ 3` and `n ≥ t + 1`.

The paper's other results are not stated or compared here; Lemma 4.1 and the 0-1 reduction of Lemma 2.1 appear
inside the proofs. The Lean
record of the paper proves the lower bounds for `Û_3(11)` and for `Û_4(n)` with `n = 8, 9, 10` through compiled checks
(`native_decide`), and with these lower bounds Theorem 1.1 for `11 ≤ n ≤ 18`, Theorem 1.3 for `n = 8, 9, 10` and
Theorem 1.2; the modules with those proofs are left out. Among the results listed as not formalized in the paper's
Table 4 are Theorem C, Proposition 5.5, the first bound of Corollary D and the lower bound `3n − 10` of Theorem 1.3 for
`n = 11, 12`.

The statements carry no hypotheses beyond those of the paper's results, restricted for Theorems 1.1 and 1.3 to the
ranges stated above and for `select_lower_general_band` to `k ≥ 4`, and Lean's kernel checks the proofs, which use only Lean's three standard axioms. The paper is a
preprint and has not been peer reviewed. The Lean proofs were written with the help of generative AI tools (publicly
available models). The author is responsible for the statements in `Challenge.lean` and for their correspondence with
the paper.

## Main statements

`Challenge.lean` copies verbatim the definitions that the statements use and states the fifteen theorems with `sorry`.
`Solution.lean` imports their proofs, and `comparator.json` lists the theorems.

| Lean (`LTP.Select.`) | paper | file |
|---|---|---|
| `step` | Lemma 1.4: a `(t, n − 1)`-selector with at least two fewer comparators | `LTP/Select/Step.lean` |
| `lower_step` | Lemma 1.4, as a transfer of lower bounds | `LTP/Select/Step.lean` |
| `U3_le10` | Theorem 1.1, `4 ≤ n ≤ 10` | `LTP/Select/U3Kernel.lean` |
| `U3_upper_exists` | Theorem 1.1, the upper bound for `4 ≤ n ≤ 18` | `LTP/Select/U3Kernel.lean` |
| `U4_le7` | Theorem 1.3, `n = 6, 7` | `LTP/Select/Top4/U4Kernel.lean` |
| `U4_upper_exists` | Theorem 1.3, the upper bound for `6 ≤ n ≤ 12` | `LTP/Select/Top4/U4Kernel.lean` |
| `select_lower_pow2` | Theorem A | `LTP/Select/Alek2.lean` |
| `U4_lower_3n_sub_11` | Theorem A for `t = 4`; the bound `3n − 11` of Corollary 5.7 | `LTP/Select/Alek.lean` |
| `U8_lower_4n_sub_30` | Theorem A for `t = 8` | `LTP/Select/Alek2.lean` |
| `select_lower_pow2_band` | Theorem B | `LTP/Select/Alek5.lean` |
| `U64_lower_7n_sub_441` | Theorem B for `t = 64` | `LTP/Select/Alek5.lean` |
| `select_lower_general` | Corollary D, the second bound without `max(0, k − 4)` (the bound itself for `k ≤ 4`) | `LTP/Select/MaxStep.lean` |
| `select_lower_general_band` | Corollary D, the second bound for `k ≥ 4` | `LTP/Select/Alek5.lean` |
| `select_lower_classes` | Remark 5.8 | `LTP/Select/Alek2.lean` |
| `select_lower_alek_succ` | Remark 5.8 with `J = 1` | `LTP/Select/Alek.lean` |

The definitions (in `Challenge.lean`, copied from `LTP/Defs.lean` and `LTP/Select/Basic.lean`):

- `Comparator n`, a pair `lo < hi < n` of lines; `Network n`, a list of comparators (the size of a network is its
  length); `Comparator.apply`, which puts the minimum of the two values on `lo` and the maximum on `hi`;
  `Network.eval`, which applies the comparators, in order, to a vector `ℕ → ℕ`;
- `Selects t n N`: on every input, every value on the lines `n − t, …, n − 1` is at least every value on the lines
  `0, …, n − t − 1`, that is, some `t` largest values end on the top `t` lines;
- `MinSelect t n s`: every network that selects the `t` largest of `n` inputs has at least `s` comparators, and some
  such network has exactly `s`, that is, `Û_t(n) = s`.

A lower bound `b` on `Û_t(n)` is stated for every network: if `N` selects the `t` largest of `n` inputs, then `b` is at
most the length of `N`. The exponents and logarithms are those of the natural numbers (`2 ^ k`, and
`Nat.log2 m = ⌊lg m⌋` for `m ≥ 1`), and the subtraction is truncated; the truncation does not matter under the
hypotheses of the statements. `⌈lg(t + 1)⌉` and `⌊lg t⌋` appear as a variable `k` with `t + 1 ≤ 2^k < 2(t + 1)` and
with `2^k ≤ t < 2^(k+1)`, respectively.

## Proof outline

The proofs follow the paper, except that the lower bounds for `Û_3(4)`, `Û_3(5)`, `Û_4(6)` and `Û_4(7)` come from
certificates, as in its Section 10, that the networks for `t = 4` are given explicitly, and that the second bound of
Corollary D counts one comparator per pruning step (below). The 0-1 reduction is `selects_of_01` (a network selects the `t` largest if it does
so on every input of 0s and 1s) and `selects_top` (a selector sends every 0-1 input with `t` ones to the vector with
ones exactly on the top `t` lines), in `LTP/Select/Basic.lean`; Lemma 2.1 itself, for the inputs with `t` ones, is not stated. The step lemma (`LTP/Select/Step.lean`) tracks the
minimum of an input: in a `(t, n)`-selector with `t ≥ 2` and `n ≥ t + 1`, the minimum that is entered on some line
meets at least two comparators (Lemma 4.1), and deleting these comparators and untangling the resulting network gives a selector on `n − 1` lines
with at least two fewer comparators. Theorems A and B and Remark 5.8 follow the 0-1 inputs by means of potentials that
count dark lines, lines that hold 0 on every 0-1 input with at most a given number of ones (Section 5;
`LTP/Select/Alek.lean`, `Alek2.lean` and `Alek5.lean`). The second bound of Corollary D is derived from them by
pruning, as the paper does, the comparators that the maximum of an input meets, which gives
`Û_t(n) ≥ Û_{t−1}(n − 1) + 1` for `n ≥ t + 1` (`LTP/Select/MaxStep.lean`); this
inequality suffices for that bound, while the paper's Lemma 5.6 removes `⌈lg⌈n/t⌉⌉` comparators at each step. The
exact values combine lower bounds from kernel-checked certificates of the exhaustive searches of Section 6
(`LTP/Select/Cert4.lean`, `Cert5.lean`, `Cert7.lean`, `LTP/Select/Top4/Cert6.lean` and `Cert7.lean`, with the
soundness of a certificate in `LTP/Select/CertSound.lean`), for `t = 3` the step lemma applied repeatedly
(`lower_chain`), and explicit networks checked by the kernel on all `2^n` inputs of 0s and 1s
(`LTP/Select/Upper.lean` and `LTP/Select/Top4/Upper.lean`).

## Trust base

Lean's kernel in Lean 4 `v4.35.0-rc3` (see `lean-toolchain`; the project has no dependencies), and the definitions and
statements in `Challenge.lean`. The only `sorry` terms are the proofs of the fifteen theorems in `Challenge.lean`, and
no Lean file of this repository declares an `axiom` or uses `native_decide` or `implemented_by` outside comments.
`Axioms.lean` prints the axioms of the fifteen theorems.

## Building

```sh
lake build             # about 3 minutes on 16 CPUs
lake build Solution    # Axioms.lean imports it
lake env lean Axioms.lean
```

Each of the fifteen theorems depends on `propext`, `Classical.choice` and `Quot.sound` only. In a clean build on 16
CPUs (3 min 24 s), the largest process used 1.7 GB, and all processes of the build together peaked at about 4.1 GB
(summed proportional set sizes, which count shared pages once and were sampled every 2 seconds).

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks that the statements
and the definitions that they use are identical and that only the permitted axioms occur, and it replays the Solution
export through nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built, `lake comparator`
printed "Your solution is okay!" after 7 min 42 s. Palomar's verification adds a third checker, con-ron, to nanoda and
Lean's kernel. With con-ron (16 workers) as its external kernel, `lake comparator` also accepted the export (7 min 10 s;
the run peaked at about 13.8 GB, measured in the same way).

## Negative controls

`lake comparator` rejects a Solution whose imported proof of `U3_le10` in `LTP/Select/U3Kernel.lean` is replaced by
`sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which `U4_le7` states `3n − 11` instead of `3n − 10`
("Challenge and solution theorem statement do not match: 'LTP.Select.U4_le7'"), and a Challenge whose copy of
`Selects` reads `<` instead of `≤` ("Const does not match between challenge and target 'LTP.Select.Selects'").

## Provenance

This repository is derived from the Lean sources in version 3 of the Lean record of the paper
([doi:10.5281/zenodo.23822160](https://doi.org/10.5281/zenodo.23822160), directory `ltp_lean` of the archive
`ltp_lean_src.tar.gz` inside `sel_lean_record.tar.gz`); the Lean sources of version 3 are those of version 2, the
version cited by the paper ([doi:10.5281/zenodo.23801200](https://doi.org/10.5281/zenodo.23801200)). This repository
contains the 27 modules imported by the kernel-checked selection results, placed under their module names, among them
shared modules such as `LTP/Defs.lean`, which also defines merging networks. The record's other modules are left out: the modules with compiled checks, the
merging-network results of the record (from the paper *Lead-pattern potentials and exact values of merging networks*),
and the programs that generated the certificates.

For the Palomar registry:

- every source file was ported to Lean's module system: each file starts with a `module` header, imports modules with
  `public import` and opens an `@[expose] public section`;
- two new modules, `LTP/Select/U3Kernel.lean` and `LTP/Select/Top4/U4Kernel.lean`, take the lower bounds that the
  kernel alone checks (`lower_3_4`, `lower_3_5`, `lower_3_7`, `lower_4_6`, `lower_4_7`, and `lower_chain`, the step
  lemma applied repeatedly) out of the record's `LTP/Select/Lower.lean` and `LTP/Select/Top4/Lower.lean`, which also
  hold the bounds with compiled checks; the new modules prove `U3_le10` and `U4_le7`, as the record's `U3` and `U4` do
  for larger ranges, and state the upper bounds as `U3_upper_exists` and `U4_upper_exists`;
- in `LTP/Select/Cert7.lean` and `LTP/Select/Top4/Cert7.lean`, the kernel check of the certificate is cut into
  theorems of at most two states each (96 and 106 theorems, in place of 6 and 7 theorems of at most 32 states), and the
  proofs of `closed7` and `closed4_7` combine them; the tables are unchanged. With at most 32 states per theorem, the
  comparator run with con-ron (16 workers) peaked at about 95 GB, more than the memory of Palomar's runners (Palomar's preflight runs con-ron with 2 workers,
  which we did not measure on that version);
- nothing else in the proofs changed;
- `lakefile.toml` no longer sets `precompileModules` and gains the libraries `Challenge` and `Solution`;
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `Axioms.lean`, `formalization.yaml`, `CITATION.cff`,
  `.gitignore`, `.github/workflows/palomar-preflight.yml` and this README were written for this repository, and
  `LICENSE` is the text of the Apache License 2.0.

## Citation and licence

Please cite the paper (T. S. Tomar, *Exact sizes of networks that select the three or four largest of n elements*,
Zenodo, [doi:10.5281/zenodo.23783463](https://doi.org/10.5281/zenodo.23783463)). The repository is licensed under the
Apache License 2.0 (`LICENSE`), the licence of the Lean record.
