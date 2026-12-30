# Vendored Dependencies

This directory holds the exact transitive import closure of all third-party
Lean 4 libraries used by `ImOdLc` (5 repositories, 855 unmodified Lean files,
289,106 lines total). No third-party Lean library is fetched over git at build
time other than Mathlib.

- [`topology-by-example/`](topology-by-example/) — David R. MacIver's
  Apache-2.0 condensation and GCH library
  (`DRMacIver/topology-by-example` @ `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`,
  55 files, 17,648 lines), compiled as `lean_lib TopologyByExample`.
- [`lean4-set-model/`](lean4-set-model/) — The-Anh Vu-Le's Apache-2.0
  `SetModel` library
  (`vltanh/lean4-set-model` @ `4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30`,
  302 files, 121,752 lines), contained Lake path dependency.
- [`lean4-steel2009/`](lean4-steel2009/) — The-Anh Vu-Le's Apache-2.0
  `DerivedModel` library
  (`vltanh/lean4-steel2009` @ `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346`,
  245 files, 79,486 lines), contained Lake path dependency.
- [`lean4-woodin2019/`](lean4-woodin2019/) — The-Anh Vu-Le's Apache-2.0
  `Woodin2019` library
  (`vltanh/lean4-woodin2019` @ `baa334b3f5783eadd9afcbadf64618d513ec0785`,
  233 files, 66,218 lines), contained Lake path dependency.
- [`lean4-ultimate-l/`](lean4-ultimate-l/) — The-Anh Vu-Le's Apache-2.0
  `UltimateL` library
  (`vltanh/lean4-ultimate-l` @ `5140b5652aa268713be5d0e2404a833078ec1046`,
  20 files, 4,002 lines), contained Lake path dependency.

All vendored Lean files are frozen unmodified (see [`FROZEN.txt`](FROZEN.txt),
[`SOURCES`](SOURCES), [`../NOTICE`](../NOTICE), and
[`../PROVENANCE.md`](../PROVENANCE.md)).
