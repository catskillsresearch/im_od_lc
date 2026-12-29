#!/usr/bin/env python3
"""Repository checks run by CI.

  check.py sources      module format and placement of `sorry` in tracked Lean files
  check.py log FILE     fail on Lean warnings in a build log, except `sorry` in ImOdLc/Stubs/
"""
import re
import subprocess
import sys

STUBS = "ImOdLc/Stubs/"
ROOT = "ImOdLc.lean"
# Frozen vendored Lean (see vendor/FROZEN.txt). Keep the module-format
# exception scoped to this tree; still reject `sorry` there.
VENDOR = "vendor/"


def strip(src):
    """Blank out comments and string literals, keeping newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        c = src[i]
        if depth:
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif two == "/-":
            depth = 1; out.append("  "); i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out.append(" "); i += 1
                if i < n:
                    out.append("\n" if src[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


IMPORT = re.compile(r"^\s*((?:(?:public|private|meta)\s+)*)import\s")
SORRY = re.compile(r"(?<![\w.'])(?:sorry|admit|sorryAx)(?![\w'!?])")


def sources():
    errs = []
    files = subprocess.run(["git", "ls-files", "*.lean"], check=True,
                           capture_output=True, text=True).stdout.split()
    for f in files:
        src = open(f, encoding="utf-8").read()
        vendored = f.startswith(VENDOR)
        if not vendored and not re.match(r"module\b", src):
            errs.append(f"{f}: file must start with `module`")
        lines = strip(src).splitlines()
        body = []
        for k, line in enumerate(lines, 1):
            m = IMPORT.match(line)
            if m:
                if not vendored and "public" not in m.group(1).split():
                    errs.append(f"{f}:{k}: imports must be `public import`")
                continue
            if line.strip() and line.strip() != "module":
                body.append(line)
            if not f.startswith(STUBS) and SORRY.search(line):
                errs.append(f"{f}:{k}: `sorry` is only allowed in {STUBS}")
        if not vendored and not any(re.search(r"(^|\s)public\s+section\b", l) for l in lines):
            if not (f == ROOT and not body):
                errs.append(f"{f}: missing `public section`")
    return errs


def log(path):
    errs = []
    for line in open(path, encoding="utf-8", errors="replace"):
        m = re.match(r"\s*warning: (.*)", line)
        if not m:
            continue
        msg = m.group(1)
        if re.match(r"(?:\./)?" + re.escape(STUBS) + r"[^:]*:\d+:\d+: declaration uses ['`]sorry['`]", msg):
            continue
        # Frozen vendor sources keep upstream warning behaviour; linters are
        # silenced on the TopologyByExample lean_lib (lakefile.toml).
        if re.search(r"(?:\./)?" + re.escape(VENDOR), msg):
            continue
        # Pinned Lake dependencies keep their own leanOptions and warning
        # behaviour. Lake reports those files under the package module path.
        if re.match(
            r"(?:\./)?(?:\.lake/packages/[^/]+/)?"
            r"(?:SetModel|DerivedModel|Woodin2019|Larson2012|UltimateL)(?:/|\.|$)",
            msg,
        ):
            continue
        errs.append(line.rstrip())
    return errs


if __name__ == "__main__":
    errs = sources() if sys.argv[1] == "sources" else log(sys.argv[2])
    for e in errs:
        print(e)
    sys.exit(1 if errs else 0)
