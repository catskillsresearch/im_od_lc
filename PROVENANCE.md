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
against this repository's Lean `v4.36.0-rc2` and Mathlib pin rather than
upstream's `v4.37.0-rc1`.

Diamond, DiamondStar and the rest of the upstream tree are not included.
`CondensationHull.lean` is included because `GCH.lean` imports it.

Layout follows `catskillsresearch/scott_models` and
`catskillsresearch/ananova-cont-2026`: `vendor/`, `vendor/SOURCES`,
`vendor/FROZEN.txt`, `vendor/README.md`, a root `lean_lib` with `srcDir`,
and linter silence on the frozen library.

## Original to this repository

`ImOdLc/MacIverCondensation.lean` is original. It proves that upstream
`lStage α` equals this repository's `Lstage α` and exports the general
condensation theorem in this repository's vocabulary.

`ImOdLc/MacIverGCH.lean` is original. It applies upstream
`gchIn_of_satisfies_axL` to the universe of all sets and exports
`gch_of_VEqualsL`: if every set is constructible, then `2 ^ κ = κ⁺` for
every infinite cardinal `κ`.
