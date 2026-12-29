# Vendored / pinned dependencies

Everything here is an **unchanged** copy of the import closure of David R.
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
