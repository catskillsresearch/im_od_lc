# Provenance

## Vendored condensation and GCH development

David R. MacIver's general condensation lemma and GCH theorem are vendored from
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`. The Lean code is
Apache-2.0 (see `vendor/topology-by-example/LICENSING.md`).

The copy is the transitive import closure of
`lean/TopologyByExample/Forcing/Constructible/GCH.lean`: 55 Lean
files, 17648 lines, stored under `vendor/topology-by-example/` with the
original module paths. Upstream copyright headers and notes that files
were written by Gemini or Claude under MacIver's direction are kept.

In-tree edits to the vendored Lean files: none. The copy is compiled
against this repository's Lean `v4.37.0-rc1` and Mathlib pin, which is
the toolchain MacIver's development was written for.

Diamond, DiamondStar and the rest of the upstream tree are not included.
`CondensationHull.lean` is included because `GCH.lean` imports it.

Layout follows `catskillsresearch/scott_models` and
`catskillsresearch/ananova-cont-2026`: `vendor/`, `vendor/SOURCES`,
`vendor/FROZEN.txt`, `vendor/README.md`, a root `lean_lib` with `srcDir`,
and linter silence on the frozen library.

## Pinned Ultimate-L formalization

The-Anh Vu-Le's Lean formalization of Alejandro Poveda's
*The failure of the Ultimate-L conjecture* is brought in as pinned Lake
git dependencies. The mathematics is Poveda's. The Lean proofs are
Vu-Le's work, not this repository's.

Pins, matching `lean4-ultimate-l` at commit
`5140b5652aa268713be5d0e2404a833078ec1046`:

- `UltimateL`: `https://github.com/vltanh/lean4-ultimate-l` at `5140b5652aa268713be5d0e2404a833078ec1046`
- `SetModel`: `https://github.com/vltanh/lean4-set-model` at `4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30`
- `DerivedModel`: `https://github.com/vltanh/lean4-steel2009` at `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346`
- `Woodin2019`: `https://github.com/vltanh/lean4-woodin2019` at `baa334b3f5783eadd9afcbadf64618d513ec0785`
- `Larson2012`: `https://github.com/vltanh/lean4-larson2012` at `444416d815f7743ab91be49cb1f40e0d9192f31a` (required by `lean4-woodin2019`)

The five upstream trees together contain about 469000 lines of Lean.
The import closure of Corollaries 3.8 and 3.9 is 787 Lean files and
266550 lines. Copying that volume under `vendor/` is impractical.
`catskillsresearch/ananova-cont-2026` already pins a large library
(Carleson) as a Lake git require, which is the layout used here.
Each package keeps its own lakefile `leanOptions`. Palomar/Challenge
files, which contain intentional `sorry`, are not imported.

Upstream LICENSE, README, CREDITS and related credit files are kept
under `vendor/lean4-ultimate-l/`, `vendor/lean4-set-model/`,
`vendor/lean4-steel2009/`, `vendor/lean4-woodin2019/` and
`vendor/lean4-larson2012/`. In-tree edits to the Lean sources: none;
Lake fetches them unmodified.

`ImOdLc/UltimateLResults.lean` exports Vu-Le's Corollary 3.8 and
Corollary 3.9. The theorems are stated over countable models of ZFC.
They are not translated into this repository's `ZFSet` development.
Upstream documents departures from the paper, and upstream states that
no person has reviewed the definitions.

## Original to this repository

`ImOdLc/MacIverCondensation.lean` is original. It proves that upstream
`lStage α` equals this repository's `Lstage α` and exports the general
condensation theorem in this repository's vocabulary.

`ImOdLc/MacIverGCH.lean` is original. It applies upstream
`gchIn_of_satisfies_axL` to the universe of all sets and exports
`gch_of_VEqualsL`: if every set is constructible, then `2 ^ κ = κ⁺` for
every infinite cardinal `κ`.

`ImOdLc/UltimateLResults.lean` is original only as a thin export of
Vu-Le's theorems, with documentation of the difference from the `ZFSet`
development.
