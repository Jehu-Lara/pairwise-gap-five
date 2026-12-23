# The pairwise independent correlation gap for five elements

[![check](https://github.com/Jehu-Lara/pairwise-gap-five/actions/workflows/check.yml/badge.svg)](https://github.com/Jehu-Lara/pairwise-gap-five/actions/workflows/check.yml)

Lean 4 proof, exact certificates and checking programs for the paper

> Reperta Laboratory and Jehu Lara, *The pairwise independent correlation gap for five elements*, version 2.1, 23 December 2026 ([PDF](paper/Reperta-Mathematics-08-v2.1.pdf)).

## Result

For a set function `f` on a finite set and a vector `x` of marginals, let `f⁺(x)` be the largest expectation of `f` over all laws of a random subset with marginals `x`, and `f⁺⁺(x)` the largest expectation over the pairwise independent ones. On five elements, the largest value of `f⁺(x) / f⁺⁺(x)` over all nonnegative monotone submodular `f` is exactly **416/311**. Up to a permutation of the elements and a positive factor on `f`, the value is attained by one function at one vector of marginals:

* `f(S)` is the number of the sets `{0,1,2}`, `{0,1,3}`, `{0,4,2}`, `{0,4,3}` that meet `S`, and `x = (9, 7, 10, 10, 7)/26`.
* The only law that attains `f⁺(x)` selects `{0}`, `{2,3}`, `{1,4}` with probabilities `9/26`, `10/26`, `7/26`.

The bound `4/3`, conjectured for all `n`, is correct for `n ≤ 4`. That it fails for `n = 5`, and the lower bound `416/311`, were known before. The upper bound and the description of the extremal cases are new here. See the introduction of the paper for the references.

| Paper | Lean theorem | File |
|---|---|---|
| Theorem 1 | `CorrelationGap.simultaneous` | `lean/statement/GapFive.lean` |
| Corollary 2 | `CorrelationGap.gap_five` | `lean/statement/GapFive.lean` |
| Theorem 3 | `CorrelationGap.three_blocks` | `lean/statement/Blocks3.lean` |
| Corollary 4 | `CorrelationGap.corollary_four` | `lean/statement/Blocks3.lean` |
| Theorem 5 | `CorrelationGap.extremal`, `extremal_law`, `equality` | `lean/statement/Extremal.lean` |
| Table 1, `n = 5, …, 13` | `L5.cota`, …, `L13.cota` | `lean/core/L05.lean`, … |

## What to read

To know what is proved, read the definitions in `lean/statement/Defs.lean` (one page, standard Mathlib vocabulary) and the statements of the theorems above. Everything else is checked by Lean.

`gap_five` reads

```lean
theorem gap_five : IsGreatest (ratios (Fin 5)) (416 / 311)
```

where `ratios ι` is the set of all `concaveClosure f x / pairwiseClosure f x` with `f` admissible, `x` in the unit cube and a positive denominator. `extremal` reads

```lean
theorem extremal {f : Finset (Fin 5) → ℝ} (hf : Admissible f) (x : Fin 5 → ℝ) :
    concaveClosure f x / pairwiseClosure f x = 416 / 311 ↔
      ∃ σ : Equiv.Perm (Fin 5), (∀ i, x i = x₀ (σ i)) ∧ ∃ c : ℝ, 0 < c ∧ ∀ S, f S = c * f₀ (relabel σ S)
```

## Layout

* `lean/core`: uses only the core library of Lean. Subsets of a five-element set are the numbers `0, …, 31`. `Minimum` is the reduction of supports, `Supports` the classification into 31 families, `D00`–`D30` the certificates of the families, `Main` the transport by permutations, `Final` and `Exact` the result over any linearly ordered field, and `L05`–`L13` the lower bounds. `Sharp`, `Face`, `V0`–`V3`, `Pairs` and `Equal` contain the case of equality: the argument, the extremal vertex, the 1,704 certificates with constant 3/4, the finite facts on permutations, and the theorem.
* `lean/statement`: uses Mathlib. States the results over the real numbers and derives them from `lean/core`.
* `lean/altered`: four files with a deliberate error. Lean must reject them.
* `check`: programs in the Python standard library that verify the certificates with integer arithmetic, independently of Lean.
* `paper`: the paper and its LaTeX source.
* `observations`: the floating-point experiments of Section 9 of the paper. They need NumPy and SciPy, and nothing else depends on them.

## Building

The project is pinned to Lean 4.27.0 and Mathlib v4.27.0.

```
lake exe cache get
lake build
```

The core layer takes about 35 minutes with two processes and needs up to 3 GB of memory per process. The expected axioms, printed during the build, are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

The core layer can also be built without Lake and without Mathlib. The script stops if a file fails, if an axiom other than the three above appears, or if one of the altered files is accepted:

```
python lean/build_core.py PATH_TO_LEAN OUTPUT_FOLDER 2
```

The workflow in `.github/workflows/check.yml` does all of this on a clean machine: `lake build`, the axioms of the seven theorems, the core layer with its altered copies, and the programs below.

## Checking the certificates without Lean

```
python check/verify.py
python check/verify_second.py check/data
python check/three_blocks.py
python check/equality.py
```

The first two were written independently of each other. The third checks Table 1 and Corollary 4 with exact fractions. The fourth checks the finite facts behind Theorem 5, with the certificates of `check/equality.json.gz`. Python 3.10 or later is needed.

A certificate file `check/data/NN.json.gz` contains the family `support` (as bit masks), the subdivision `trees` and the list `certs` of records `[u, v, k, terms]`. In `terms`, the indices 0–31 are the masses `w`, 32–36 the multipliers of the monotonicity rows, and 37–116 those of the submodularity rows, in the order described in the paper.

## Use of artificial intelligence

The mathematics, the programs, the Lean files and the paper were produced by AI systems (OpenAI GPT-6.3 Astra and Anthropic Claude Opus 5.6) under the direction of Jehu Lara. Claude Opus 5.5 and Gemini 4 Neon commented on some earlier drafts. No person has checked the arguments line by line. Corrections are welcome as issues in this repository.

## License

Apache License 2.0, see `LICENSE`.
