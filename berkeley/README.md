# Berkeley canonical model, December 28, 2026

Isolated Lean 4 project for Theorem 3.11 of the Berkeley Inner Model Theory Group,
*A canonical model of set theory* (December 28, 2026).

The root repository is still on Lean 4.36.0-rc2. This directory has its own `lakefile.toml` and
`lean-toolchain` on v4.37.0-rc1, and requires The-Anh Vu-Le's libraries at the pinned commits
listed in `STATUS.md`. If the root upgrade lands, these modules should be moved onto the
vendored libraries and this temporary lakefile dropped.

```sh
cd berkeley
lake exe cache get
lake build
```

See `STATUS.md` for the map from numbered results to Lean names.
