# Status of the December 28, 2026 formalization

This directory is part of the root Lean 4.37.0-rc1 build, as the library `BerkeleyCanonical`.
It follows the December 28, 2026 text of the Berkeley Inner Model Theory Group, *A canonical
model of set theory*. The December 27 copy in `sources/berkeley2026_canonical_model.pdf` is
retained because the older `ImOdLc/Berkeley` skeleton still follows that numbering. The root
upgrade that pins Vu-Le's libraries has landed, so the temporary isolated lakefile was dropped.

Libraries of The-Anh Vu-Le, Apache-2.0:

* [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) at `5140b56`
* [lean4-set-model](https://github.com/vltanh/lean4-set-model) at `4bc5e18c`
* [lean4-steel2009](https://github.com/vltanh/lean4-steel2009) at `ccfb972c`
* [lean4-woodin2019](https://github.com/vltanh/lean4-woodin2019) at `baa334b3`

Woodin's *Suitable extender models I* is paywalled. Substitutes:

* John Spoerl, *Cardinals Beyond Choice and the HOD-Dichotomy*, 2020
* Toshimichi Usuba, *Choiceless Löwenheim–Skolem property and uniform definability of grounds*, 2021, Corollary 2
* Aguilera–Bagaria–Lücke, *Large cardinals, structural reflection, and the HOD Conjecture*, 2024, Theorem 6.6
* Gabriel Goldberg, *Even ordinals and the Kunen inconsistency*, arXiv:2006.01084, Theorem 6.18

No `sorry` and no new axioms. Unproved steps are named hypotheses. A conditional theorem is
labelled as conditional.

## Numbered results

| Paper | Lean name | State |
| --- | --- | --- |
| Def. 2.1, functions | `IsGFn`, `Below`, `KCanonFn`, `CanonFn` | defined |
| Def. 2.1, sets | `KCanon`, `Canon`, `C` | defined |
| Def. 2.2 | `N`, `NPart`, `Fset`, `Fvec` | defined, equivalent form `⋃_η L(C_η)[F_η]` |
| Def. 2.12 | not yet | remaining |
| Club filter on `P_{ω₁}(X)` | `Club`, `ClubOn`, `exists_closed_countable` | proved |
| `∅` is `κ`-canonical | `kcanon_empty` | proved |
| `∅ ∈ C_η` if a supercompact exists | `empty_mem_C` | proved |
| every ordinal belongs to `N` | `N.ord` | proved |
| `C_η ∈ N` | `C_mem_N` | proved |
| 2.3–2.32 | — | remaining |
| 3.1–3.5 | — | remaining |
| 3.6 | `theorem_3_6` | proved from Woodin 2019, Theorem 6.26 |
| 3.7 | `Theorem37` | hypothesis |
| 3.8–3.9 | — | remaining; 3.8 is Hamkins uniqueness |
| 3.10 | `Theorem310` | hypothesis |
| 3.11 | `theorem_3_11_of` | conditional on the named hypotheses |
| 3.12 | `Proposition312` | hypothesis |
| 3.13, covering input | `hasCover_of_singLimExt` | proved from `Theorem37` |
| 3.13 | `Proposition313` | hypothesis |
| Woodin 227 | `Woodin227` | hypothesis; Spoerl Theorem 41 / Usuba Corollary 2 |
| Woodin 226 | `Woodin226` | hypothesis; Spoerl Theorem 46 / ABL Theorem 6.6 / Goldberg Theorem 6.18 |
| HOD Dichotomy | `Woodin2019.theorem3_8` | proved in `lean4-woodin2019` |
| Weak HOD Conjecture fails from a countermodel | `weakHODConjecture_fails_of_countermodel` | proved |

## Fully proved

* Club existence on `P_{ω₁}(X)` from a finite-set algebra, via a countable hull.
* The empty set of ordinals is `κ`-canonical for every `κ`.
* If a supercompact exists, `C_η` is nonempty.
* Every ordinal belongs to `N`, and each `C_η` belongs to `N`.
* Theorem 3.6 from the `Woodin2019` development of weak extender models.
* The `λ`-cover property of `N` at a singular limit of extendibles, from Theorem 3.7.
* Failure of the Weak HOD Conjecture from a countable ZFC countermodel with an extendible.

## Conditional

* `theorem_3_11_of`: Theorem 3.11 from `ClassOfExt`, `Theorem37`, `Theorem310`, `Proposition312`,
  `Woodin227`, `Proposition313`, `Woodin226`, `HODSuccessorDrop` and `CutToSetModel`.

## Remaining

Section 2, Theorems 3.7–3.12, the successor computation in Proposition 3.13, Woodin 226 and 227,
and the Galvin–Hajnal rank comparison used in Definition 2.1. Definition 2.1 currently uses an
equivalent same-predecessor reading of “least of its rank”; the rank function itself is not yet
defined.
