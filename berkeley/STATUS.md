# Status of the December 28, 2026 formalization

This directory is part of the root Lean 4.37.0-rc1 build, as the library `BerkeleyCanonical`.
It follows the December 28, 2026 text of the Berkeley Inner Model Theory Group, *A canonical
model of set theory*.

Libraries of The-Anh Vu-Le, Apache-2.0:

* [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) at `5140b56`
* [lean4-set-model](https://github.com/vltanh/lean4-set-model) at `4bc5e18c`
* [lean4-steel2009](https://github.com/vltanh/lean4-steel2009) at `ccfb972c`
* [lean4-woodin2019](https://github.com/vltanh/lean4-woodin2019) at `baa334b3`

No `sorry` and no new axioms. Placeholder theorems and unfaithful named hypotheses from the
previous revision have been removed.

## Definitions

| Paper | Lean name | State |
| --- | --- | --- |
| Club filter on `P_{ω₁}(X)` | `Club`, `ClubOn`, `exists_closed_countable` | proved |
| Galvin–Hajnal order | `GHLt`, `GHLe`, `Below` | defined |
| Galvin–Hajnal rank | `GHRankLt`, `SameGHRank`, `GHRank` | defined by the recursive rank clauses |
| Def. 2.1, functions | `KCanonFn` | defined as `≤_GH`-least of its rank |
| Def. 2.1, sets | `KCanon`, `Canon`, `InC` | defined; `C_η` is kept as a class |
| Def. 2.2 | — | not formalized; the previous `L(C_η × F_η)` representation was removed |
| Def. 3.5 | upstream `IsWeakExtenderModel` | requires ZFC; does not apply to choiceless `N` |

`C_η = sep (power η) Canon` is legitimate only if `Canon` is first-order definable. The rank
predicate is currently the unique solution of the recursive clauses, written by quantifying over
Lean predicates. That quantification is not first-order, so separation is not applied to `Canon`.

## Fully proved

* Club existence on `P_{ω₁}(X)` from a finite-set algebra, via a countable hull.
* The empty set of ordinals is `κ`-canonical for every `κ`.
* If a supercompact exists, `∅` is a canonical subset of every ordinal.
* In ZF, `cardSucc x` is the Hartogs number of `x` and is a cardinal.
* In ZF, if `λ⁺` is a limit and there is no cofinal map from `λ` into `λ⁺`, then `λ⁺` is regular.
* In ZF, a `κ`-complete nonprincipal ultrafilter on `κ` forbids an injection from `κ` into
  `P(α)` for `α < κ`.
* Upstream Theorem 6.26 for ZFC weak extender models, and the `λ`-cover property at a singular
  limit of extendibles, for a class that is an upstream weak extender model at every extendible.
* If `δ` is extendible and some regular `κ ≥ δ` is `ω`-strongly measurable in HOD, then the HOD
  Hypothesis fails. This uses `Woodin2019.theorem3_8`.

## Not proved

* Existence of a solution of the Galvin–Hajnal rank clauses, and first-order definability of
  `Canon`. Until that is proved, `KCanonFn` is the intended definition but is not yet known to
  be non-vacuous.
* Relative constructibility `L(C_η)[F_η]` with `F_η` as a predicate. `Model.lean` was removed
  rather than kept in the incorrect form `L(C_η × F_η)`.
* Woodin 227: that a singular limit of supercompact cardinals has regular successor. The ZF
  reduction to the non-existence of a cofinal map is proved. The Löwenheim–Skolem argument of
  Usuba Corollary 2 is not yet formalized.
* Proposition 3.13.
* The comparison `(λ⁺)^{HOD} < λ⁺` from measurability of `λ⁺` in a class containing HOD.
* Woodin 226 and Theorems 3.7–3.12.
* Theorem 3.11.

## Upstream mismatch

`Woodin2019.IsWeakExtenderModel N δ` extends `IsInnerModel N`, which requires
`IsZFC (classSub N)`. The paper's Definition 3.5 is choiceless. Results that cite the upstream
predicate are labelled as such and are not presented as applying to the model `N` of the paper.
