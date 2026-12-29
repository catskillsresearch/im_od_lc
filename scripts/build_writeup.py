#!/usr/bin/env python3
"""Assemble the ImOdLc writeup: diagrams, Unicode listings, and arxiv.tex."""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "Writeup"))
from catalog import CHAPTERS, MODULES  # noqa: E402

GITHUB = "https://github.com/catskillsresearch/im_od_lc/blob/main/"
FIG = ROOT / "figures"
PREAMBLE = ROOT / "scripts" / "tex_preamble.tex"
LITERATE_RE = re.compile(r"\{([^}]+)\}\{\{")


def literate_chars() -> set[str]:
    text = PREAMBLE.read_text(encoding="utf-8")
    start = text.find("\\lstdefinestyle{leanbox}")
    end = text.find("\n}", start)
    block = text[start:end]
    chars: set[str] = set()
    for key in LITERATE_RE.findall(block):
        chars.update(key)
    return chars


def lean_files() -> set[str]:
    return {str(p.relative_to(ROOT)) for p in (ROOT / "ImOdLc").rglob("*.lean")}


def check_catalog() -> None:
    catalog = {m["file"] for m in MODULES}
    # UltimateLResults is printed once; the catalog still lists it.
    actual = lean_files()
    if catalog != actual:
        missing = sorted(actual - catalog)
        extra = sorted(catalog - actual)
        raise SystemExit(
            "catalog and Lean files disagree\n"
            f"  missing from catalog: {missing}\n"
            f"  extra in catalog: {extra}"
        )
    chapters = {c["id"] for c in CHAPTERS}
    if chapters != set(range(1, 24)):
        raise SystemExit(f"chapters must be 1..23, got {sorted(chapters)}")
    for m in MODULES:
        for field in ("title", "expo"):
            text = m[field]
            if any(ord(ch) < 32 and ch not in "\n\t" for ch in text):
                raise SystemExit(f"control character in {m['file']} {field}")
        quote = m.get("quote")
        if quote and any(ord(ch) < 32 and ch not in "\n\t" for ch in quote["text"]):
            raise SystemExit(f"control character in quote of {m['file']}")


def sanitize_listing(text: str, source: str) -> str:
    allowed = literate_chars()
    missing: list[str] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        for ch in line:
            if ord(ch) < 32 and ch not in "\t":
                raise SystemExit(f"{source}:{lineno}: control character U+{ord(ch):04X}")
            if ord(ch) >= 128 and ch not in allowed:
                missing.append(f"  {source}:{lineno}: U+{ord(ch):04X} {ch!r}")
    if missing:
        raise SystemExit(
            "Unmapped Lean characters; refusing to transliterate them.\n"
            + "\n".join(missing[:30])
        )
    if "\\end{lstlisting}" in text:
        raise SystemExit(f"{source} contains \\end{{lstlisting}}")
    return text


def imports_of(path: Path) -> list[str]:
    src = path.read_text(encoding="utf-8")
    found = []
    for m in re.finditer(r"^(?:public\s+)?import\s+(\S+)", src, re.M):
        mod = m.group(1)
        if mod.startswith("ImOdLc"):
            found.append(mod)
    return found


def mod_to_file(mod: str) -> str:
    return "ImOdLc.lean" if mod == "ImOdLc" else mod.replace(".", "/") + ".lean"


def wrap_label(text: str, width: int = 26) -> str:
    repl = {
        r"\omega": "ω", r"\kappa": "κ", r"\lambda": "λ", r"\alpha": "α",
        r"\delta": "δ", r"\neq": "≠", r"\subseteq": "⊆", r"\in": "∈",
        r"\mathrm{HOD}": "HOD", r"\mathrm{Ultimate}": "Ultimate",
        r"\text{-}": "-", r"\kappa,\kappa": "κ,κ",
        r"V=L": "V=L", r"V=\mathrm{HOD}": "V=HOD",
        r"V\neq L": "V≠L", r"V\neq\mathrm{HOD}": "V≠HOD",
        r"L_{\kappa,\kappa}": "Lκ,κ", r"V_{\omega+\omega}": "Vω+ω",
        r"V_\kappa": "Vκ", r"{\L}o\'s": "Łoś", r"\L{}": "Ł",
    }
    for src, dst in repl.items():
        text = text.replace(src, dst)
    text = text.replace("$", "").replace("{", "").replace("}", "").replace("\\", "")
    words = text.split()
    lines, cur = [], ""
    for word in words:
        trial = word if not cur else cur + " " + word
        if cur and len(trial) > width:
            lines.append(cur)
            cur = word
        else:
            cur = trial
    if cur:
        lines.append(cur)
    return "\\n".join(lines)


def write_dot(name: str, nodes: list[tuple[str, str]], edges: list[tuple[str, str]]) -> None:
    FIG.mkdir(exist_ok=True)
    lines = [
        "digraph G {",
        "  rankdir=TB;",
        '  graph [fontname="Times", fontsize=11, pad=0.25, dpi=220];',
        '  node [shape=box, fontname="Times", fontsize=11, margin="0.10,0.05"];',
        "  edge [arrowsize=0.7];",
    ]
    for key, label in nodes:
        safe = label.replace('"', "'")
        lines.append(f'  "{key}" [label="{safe}"];')
    for a, b in edges:
        lines.append(f'  "{a}" -> "{b}";')
    lines.append("}")
    dot = FIG / f"{name}.dot"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.check_call(["dot", "-Tsvg", str(dot), "-o", str(FIG / f"{name}.svg")])
    subprocess.check_call(["dot", "-Tpng", "-Gdpi=220", str(dot), "-o", str(FIG / f"{name}.png")])


def diagrams() -> None:
    if FIG.exists():
        for old in FIG.iterdir():
            if old.suffix in {".png", ".svg", ".dot"}:
                old.unlink()
    file_chapter = {m["file"]: m["chapter"] for m in MODULES}
    edges = set()
    for m in MODULES:
        for imp in imports_of(ROOT / m["file"]):
            dest = mod_to_file(imp)
            if dest in file_chapter and file_chapter[dest] != m["chapter"]:
                edges.add((m["chapter"], file_chapter[dest]))

    def nodes_for(ids: set[int]) -> list[tuple[str, str]]:
        return [
            (str(c["id"]), wrap_label(f"{c['id']}. {c['title']}", 30))
            for c in CHAPTERS
            if c["id"] in ids
        ]

    early = {(a, b) for a, b in edges if a <= 12 and b <= 12}
    write_dot(
        "early-results-dependencies",
        nodes_for(set(range(1, 13))),
        sorted((str(a), str(b)) for a, b in early),
    )
    late = {(a, b) for a, b in edges if a >= 13 or b >= 13}
    late_ids = {a for a, b in late} | {b for a, b in late} | set(range(13, 24))
    write_dot(
        "later-results-dependencies",
        nodes_for(late_ids),
        sorted((str(a), str(b)) for a, b in late),
    )
    for c in CHAPTERS:
        mods = [m for m in MODULES if m["chapter"] == c["id"] and m.get("listing", True)]
        files = {m["file"] for m in mods}
        if len(files) < 2:
            continue
        ns = [(m["file"], wrap_label(m["title"])) for m in mods]
        es = []
        for m in mods:
            for imp in imports_of(ROOT / m["file"]):
                dest = mod_to_file(imp)
                if dest in files:
                    es.append((m["file"], dest))
        write_dot(c["figure"], ns, es)


def listing_block(rel: str) -> str:
    body = sanitize_listing((ROOT / rel).read_text(encoding="utf-8"), rel)
    return "\\begin{lstlisting}[style=leanbox]\n" + body + "\n\\end{lstlisting}\n"


def quote_box(q: dict | None) -> str:
    if not q:
        return ""
    return "\\begin{sourcequote}{" + q["cite"] + "}\n" + q["text"] + "\n\\end{sourcequote}\n"


def figure(name: str, caption: str) -> str:
    return (
        "\\begin{figure}[H]\\centering\n"
        f"\\includegraphics[width=\\textwidth,height=0.72\\textheight,keepaspectratio]{{figures/{name}.png}}\n"
        f"\\caption{{{caption}}}\n"
        "\\end{figure}\n"
    )


def build_tex() -> None:
    check_catalog()
    diagrams()
    front = (ROOT / "Writeup" / "front.tex").read_text(encoding="utf-8")
    parts = [front]
    parts.append("\\section*{Library root}\n\\addcontentsline{toc}{section}{Library root}\n")
    parts.append(
        "The file \\texttt{ImOdLc.lean} imports the modules of the library. "
        "It declares no mathematical content of its own.\n"
    )
    parts.append("\\textbf{\\href{" + GITHUB + "ImOdLc.lean}{ImOdLc.lean}}\n")
    parts.append(listing_block("ImOdLc.lean"))
    parts.append("\\setcounter{section}{0}\n")

    for ch in CHAPTERS:
        parts.append(f"\\section{{{ch['title']}}}\n")
        parts.append(ch["blurb"] + "\n")
        fig = FIG / f"{ch['figure']}.png"
        if fig.exists():
            parts.append(figure(ch["figure"], ch["caption"]))
        for m in MODULES:
            if m["chapter"] != ch["id"]:
                continue
            parts.append(f"\\subsection{{{m['title']}}}\n")
            parts.append(quote_box(m.get("quote")))
            parts.append("\\ai\n")
            parts.append(m["expo"] + "\n")
            if m.get("listing", True):
                parts.append(
                    "\\textbf{\\href{" + GITHUB + m["file"] + "}{" + m["file"].replace("_", "\\_") + "}}\n"
                )
                parts.append(listing_block(m["file"]))
            elif m.get("listing_ref"):
                parts.append(m["listing_ref"] + "\n")

    parts.append("\\section*{References}\n\\addcontentsline{toc}{section}{References}\n")
    parts.append("\\bibliographystyle{plainnat}\n\\bibliography{references}\n")
    parts.append("\\end{document}\n")

    preamble = PREAMBLE.read_text(encoding="utf-8")
    lst = (ROOT / "scripts" / "lstlean.tex").read_text(encoding="utf-8")
    preamble = preamble.replace("\\input{lstlean}", lst)
    title = r"""
\title{\textbf{Inner Models, Ordinal Definability, and Large Cardinals in Lean 4}}
\author[1]{\textbf{Lars Warren Ericson}}
\affil[1]{Catskills Research Company}
\affil[1]{\url{https://github.com/catskillsresearch/im_od_lc}}
\affil[1]{\texttt{lars.ericson@catskillsresearch.com}}
\date{\today}
\begin{document}
\maketitle
\begin{center}
\small
\textbf{ORCID:} 0000-0001-8299-9361 \\
\textbf{Palomar:} TBD
\end{center}
"""
    abstract = (ROOT / "Writeup" / "abstract.tex").read_text(encoding="utf-8")
    tex = (
        preamble
        + title
        + "\\begin{abstract}\\footnotesize\n"
        + abstract
        + "\n\\end{abstract}\n\\clearpage\n\\tableofcontents\n\\clearpage\n\\listoffigures\n\\clearpage\n"
        + "\n".join(parts)
    )
    (ROOT / "arxiv.tex").write_text(tex, encoding="utf-8")
    print("wrote arxiv.tex", (ROOT / "arxiv.tex").stat().st_size)


if __name__ == "__main__":
    build_tex()
