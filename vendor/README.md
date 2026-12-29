# Vendored / pinned dependencies

Everything here is an **unchanged** copy of the import closure of David R.
MacIver's condensation development in
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`.

- `topology-by-example/`: compiled as this package's `lean_lib TopologyByExample`
  (`srcDir = "vendor/topology-by-example"`), not as a Lake path dependency,
  following the `catskillsresearch/scott_models` and
  `catskillsresearch/ananova-cont-2026` layout. Import concrete modules only.
  The GCH development is not included.

Pins and the upstream SHA: `SOURCES`. Frozen revision, copy date and in-tree
edits: `FROZEN.txt`. The Lean files keep their upstream copyright headers and
AI-authorship notes. The bridge to this repository's constructible hierarchy
lives in `ImOdLc/MacIverCondensation.lean`, not in `vendor/`.
