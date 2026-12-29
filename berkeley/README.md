# Berkeley canonical model, December 28, 2026

Lean development toward Theorem 3.11 of the Berkeley Inner Model Theory Group,
*A canonical model of set theory* (December 28, 2026).

The root project is on Lean v4.37.0-rc1 and already requires The-Anh Vu-Le's
libraries at the pinned commits. This directory is part of the root build as the
`BerkeleyCanonical` library. The temporary isolated lakefile has been dropped.

```sh
lake build BerkeleyCanonical
```

See `STATUS.md` for the map from numbered results to Lean names, including what is
proved and what remains.
