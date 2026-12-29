# Vendored / pinned dependencies

## MacIver condensation and GCH

`topology-by-example/` is an **unchanged** copy of the import closure of David R.
MacIver's GCH development in
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`. That closure includes the
condensation development previously vendored for `ImOdLc/MacIverCondensation.lean`.

- `topology-by-example/`: compiled as this package's `lean_lib TopologyByExample`
  (`srcDir = "vendor/topology-by-example"`), not as a Lake path dependency,
  following the `catskillsresearch/scott_models` and
  `catskillsresearch/ananova-cont-2026` layout. Import concrete modules only.

Pins and the upstream SHA: `SOURCES`. Frozen revision, copy date and in-tree
edits: `FROZEN.txt`. The Lean files keep their upstream copyright headers and
AI-authorship notes. The bridges to this repository live in
`ImOdLc/MacIverCondensation.lean` and `ImOdLc/MacIverGCH.lean`, not in `vendor/`.

## Ultimate-L formalization

The-Anh Vu-Le's Lean formalization of Alejandro Poveda's paper is a pinned
Lake git dependency rather than a copy of the Lean sources. The five upstream
trees are about 469000 lines; the import closure of the two exported
corollaries is 787 files and 266550 lines. Copying that volume is impractical.
`catskillsresearch/ananova-cont-2026` already pins a large library (Carleson)
as a Lake git require.

The directories `lean4-ultimate-l/`, `lean4-set-model/`, `lean4-steel2009/`,
`lean4-woodin2019/` and `lean4-larson2012/` keep the upstream LICENSE, README
and credit files. Lake fetches the Lean sources at the commits in `SOURCES`.
Palomar/Challenge files are not imported.

The mathematics is Poveda's. The Lean proofs are Vu-Le's work, not this
repository's. Upstream documents departures from the paper, and upstream
states that no person has reviewed the definitions.
