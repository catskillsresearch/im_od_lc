#!/usr/bin/env python3
"""Assemble the ImOdLc writeup: diagrams, listings, and arxiv.tex."""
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
LIST = ROOT / "lean-listings"

# Unicode that the leanbox literate table does not cover is rewritten.
FALLBACK = {
    "¬": r"\ensuremath{\neg}",
    "·": r"\ensuremath{\cdot}",
    "×": r"\ensuremath{\times}",
    "é": r"\'{e}",
    "ó": r"\'{o}",
    "ö": r'\"{o}',
    "ü": r'\"{u}',
    "Ł": r"\L{}",
    "ő": r"\H{o}",
    "ś": r"\'{s}",
    "ǎ": r"\v{a}",
    "̂": "",
    "̄": "",
    "ᶜ": r"\ensuremath{^{c}}",
    "ᶠ": r"\ensuremath{^{f}}",
    "Ḣ": r"\ensuremath{\dot{H}}",
    "Ṡ": r"\ensuremath{\dot{S}}",
    "–": "-",
    "‖": r"\ensuremath{\Vert}",
    "…": "...",
    "‹": "<",
    "›": ">",
    "⁺": r"\ensuremath{^{+}}",
    "⁻": r"\ensuremath{^{-}}",
    "₀": r"\ensuremath{_0}",
    "₁": r"\ensuremath{_1}",
    "₂": r"\ensuremath{_2}",
    "ₙ": r"\ensuremath{_n}",
    "⃗": r"\ensuremath{^{\rightarrow}}",
    "ℕ": r"\ensuremath{\mathbb{N}}",
    "ℝ": r"\ensuremath{\mathbb{R}}",
    "ℤ": r"\ensuremath{\mathbb{Z}}",
    "ℳ": r"\ensuremath{\mathcal{M}}",
    "ℵ": r"\ensuremath{\aleph}",
    "←": r"\ensuremath{\leftarrow}",
    "→": r"\ensuremath{\rightarrow}",
    "↓": r"\ensuremath{\downarrow}",
    "↔": r"\ensuremath{\leftrightarrow}",
    "↥": r"\ensuremath{\Uparrow}",
    "↦": r"\ensuremath{\mapsto}",
    "↪": r"\ensuremath{\hookrightarrow}",
    "↾": r"\ensuremath{\upharpoonright}",
    "⇒": r"\ensuremath{\Rightarrow}",
    "∀": r"\ensuremath{\forall}",
    "∃": r"\ensuremath{\exists}",
    "∅": r"\ensuremath{\emptyset}",
    "∈": r"\ensuremath{\in}",
    "∉": r"\ensuremath{\notin}",
    "∖": r"\ensuremath{\setminus}",
    "∘": r"\ensuremath{\circ}",
    "∞": r"\ensuremath{\infty}",
    "∧": r"\ensuremath{\wedge}",
    "∨": r"\ensuremath{\vee}",
    "∩": r"\ensuremath{\cap}",
    "∪": r"\ensuremath{\cup}",
    "≃": r"\ensuremath{\simeq}",
    "≠": r"\ensuremath{\neq}",
    "≤": r"\ensuremath{\leq}",
    "≥": r"\ensuremath{\geq}",
    "≺": r"\ensuremath{\prec}",
    "⊂": r"\ensuremath{\subset}",
    "⊆": r"\ensuremath{\subseteq}",
    "⊇": r"\ensuremath{\supseteq}",
    "⊓": r"\ensuremath{\sqcap}",
    "⊔": r"\ensuremath{\sqcup}",
    "⊕": r"\ensuremath{\oplus}",
    "⊗": r"\ensuremath{\otimes}",
    "⊢": r"\ensuremath{\vdash}",
    "⊤": r"\ensuremath{\top}",
    "⊥": r"\ensuremath{\perp}",
    "⊩": r"\ensuremath{\Vdash}",
    "⋂": r"\ensuremath{\bigcap}",
    "⋃": r"\ensuremath{\bigcup}",
    "□": r"\ensuremath{\square}",
    "▸": r"\ensuremath{\blacktriangleright}",
    "◁": r"\ensuremath{\triangleleft}",
    "⟦": r"\ensuremath{[\![}",
    "⟧": r"\ensuremath{]\!]}",
    "⟨": r"\ensuremath{\langle}",
    "⟩": r"\ensuremath{\rangle}",
    "⦃": r"\{",
    "⦄": r"\}",
    "⨆": r"\ensuremath{\bigsqcup}",
    "𝒞": r"\ensuremath{\mathcal{C}}",
    "𝒳": r"\ensuremath{\mathcal{X}}",
    "𝔠": r"\ensuremath{\mathfrak{c}}",
    "α": r"\ensuremath{\alpha}",
    "β": r"\ensuremath{\beta}",
    "γ": r"\ensuremath{\gamma}",
    "δ": r"\ensuremath{\delta}",
    "ε": r"\ensuremath{\varepsilon}",
    "ζ": r"\ensuremath{\zeta}",
    "η": r"\ensuremath{\eta}",
    "θ": r"\ensuremath{\theta}",
    "ι": r"\ensuremath{\iota}",
    "κ": r"\ensuremath{\kappa}",
    "λ": r"\ensuremath{\lambda}",
    "μ": r"\ensuremath{\mu}",
    "ν": r"\ensuremath{\nu}",
    "ξ": r"\ensuremath{\xi}",
    "π": r"\ensuremath{\pi}",
    "ρ": r"\ensuremath{\rho}",
    "σ": r"\ensuremath{\sigma}",
    "τ": r"\ensuremath{\tau}",
    "φ": r"\ensuremath{\varphi}",
    "χ": r"\ensuremath{\chi}",
    "ψ": r"\ensuremath{\psi}",
    "ω": r"\ensuremath{\omega}",
    "Γ": r"\ensuremath{\Gamma}",
    "Δ": r"\ensuremath{\Delta}",
    "Θ": r"\ensuremath{\Theta}",
    "Π": r"\ensuremath{\Pi}",
    "Σ": r"\ensuremath{\Sigma}",
    "Φ": r"\ensuremath{\Phi}",
    "Ψ": r"\ensuremath{\Psi}",
    "§": r"\S{}",
}


def sanitize_listing(text: str) -> str:
    # pdfLaTeX listings is unreliable on raw UTF-8, so non-ASCII is
    # rewritten to an ASCII spelling before the listing is printed.
    out = []
    for ch in text:
        if ord(ch) < 128:
            out.append(ch)
        elif ch in "\u0302\u0304":
            continue
        else:
            repl = _ascii(ch)
            if repl == "?":
                raise SystemExit(f"unmapped listing character U+{ord(ch):04X} {ch!r}")
            out.append(repl)
    return "".join(out)


def _ascii(ch: str) -> str:
    table = {
        "¬": "not ", "·": "*", "×": "x", "é": "e", "ó": "o", "ö": "o", "ü": "u",
        "Ł": "L", "ő": "o", "ś": "s", "ǎ": "a", "̂": "", "̄": "",
        "ᶜ": "^c", "ᶠ": "^f", "Ḣ": "H", "Ṡ": "S", "–": "-", "‖": "||",
        "…": "...", "‹": "<", "›": ">", "⁺": "^+", "⁻": "^-",
        "₀": "_0", "₁": "_1", "₂": "_2", "ₙ": "_n", "⃗": "", "¹": "^1", "ι": "i",
        "ℕ": "Nat", "ℝ": "Real", "ℤ": "Int", "ℳ": "M", "ℵ": "aleph",
        "←": "<-", "→": "->", "↓": "", "↔": "<->", "↥": "", "↦": "|->",
        "↪": ">->", "↾": "|", "⇒": "=>", "∀": "forall ", "∃": "exists ",
        "∅": "{}", "∈": " in ", "∉": " notin ", "∖": " \\ ", "∘": " o ",
        "∞": "inf", "∧": " /\\ ", "∨": " \\/ ", "∩": " cap ", "∪": " cup ",
        "≃": "~", "≠": "!=", "≤": "<=", "≥": ">=", "≺": "<",
        "⊂": " sub ", "⊆": " subeq ", "⊇": " supeq ", "⊓": " cap ", "⊔": " cup ",
        "⊕": "+", "⊗": "x", "⊢": "|-", "⊤": "top", "⊥": "bot", "⊩": "|-",
        "⋂": "Cap", "⋃": "Cup", "□": "[]", "▸": "|>", "◁": "<|",
        "⟦": "[[", "⟧": "]]", "⟨": "<", "⟩": ">", "⦃": "{", "⦄": "}",
        "⨆": "Sup", "𝒞": "C", "𝒳": "X", "𝔠": "c",
        "α": "a", "β": "b", "γ": "g", "δ": "d", "ε": "e", "ζ": "z",
        "η": "eta", "θ": "th", "ι": "i", "κ": "k", "λ": "fun ", "μ": "m",
        "ν": "n", "ξ": "xi", "π": "pi", "ρ": "r", "σ": "s", "τ": "t",
        "φ": "phi", "χ": "chi", "ψ": "psi", "ω": "w",
        "Γ": "Gamma", "Δ": "Delta", "Θ": "Theta", "Π": "Pi", "Σ": "Sigma",
        "Φ": "Phi", "Ψ": "Psi", "§": "S",
    }
    return table.get(ch, "?")


def imports_of(path: Path) -> list[str]:
    src = path.read_text(encoding="utf-8")
    found = []
    for m in re.finditer(r"^(?:public\s+)?import\s+(\S+)", src, re.M):
        mod = m.group(1)
        if mod.startswith("ImOdLc"):
            found.append(mod)
    return found


def mod_to_file(mod: str) -> str:
    if mod == "ImOdLc":
        return "ImOdLc.lean"
    return mod.replace(".", "/") + ".lean"


def wrap_label(text: str, width: int = 24) -> str:
    text = text.replace("$", "").replace("\\", "")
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
        '  rankdir=TB;',
        '  graph [fontname="Times", fontsize=10, pad=0.2];',
        '  node [shape=box, fontname="Times", fontsize=9, margin="0.08,0.04"];',
        '  edge [arrowsize=0.6];',
    ]
    for key, label in nodes:
        safe = label.replace('"', "'")
        lines.append(f'  "{key}" [label="{safe}"];')
    for a, b in edges:
        lines.append(f'  "{a}" -> "{b}";')
    lines.append("}")
    dot = FIG / f"{name}.dot"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    svg = FIG / f"{name}.svg"
    png = FIG / f"{name}.png"
    subprocess.check_call(["dot", "-Tsvg", str(dot), "-o", str(svg)])
    subprocess.check_call(["dot", "-Tpng", "-Gdpi=140", str(dot), "-o", str(png)])


def diagrams() -> list[str]:
    by_file = {m["file"]: m for m in MODULES}
    # Overview: one node per chapter, edge when a file of A imports a file of B.
    file_chapter = {m["file"]: m["chapter"] for m in MODULES}
    def chapter_nodes(lo, hi):
        return [(str(c["id"]), wrap_label(f"{c['id']}. {c['title']}", 28)) for c in CHAPTERS if lo <= c["id"] <= hi]

    edges = set()
    for m in MODULES:
        src = ROOT / m["file"]
        for imp in imports_of(src):
            dest = mod_to_file(imp)
            if dest in file_chapter and file_chapter[dest] != m["chapter"]:
                edges.add((str(m["chapter"]), str(file_chapter[dest])))
    write_dot("overview-early", chapter_nodes(1, 12),
              sorted(e for e in edges if int(e[0]) <= 12 and int(e[1]) <= 12))
    late_edges = sorted(e for e in edges if int(e[0]) >= 13 or int(e[1]) >= 13)
    late_ids = {int(a) for a, b in late_edges} | {int(b) for a, b in late_edges} | set(range(13, 24))
    late_nodes = [(str(c["id"]), wrap_label(f"{c['id']}. {c['title']}", 28)) for c in CHAPTERS if c["id"] in late_ids]
    write_dot("overview-late", late_nodes, late_edges)
    names = ["overview-early", "overview-late"]
    for c in CHAPTERS:
        mods = [m for m in MODULES if m["chapter"] == c["id"]]
        if len(mods) < 2:
            continue
        files = {m["file"] for m in mods}
        ns = [(m["file"], wrap_label(m["title"])) for m in mods]
        es = []
        for m in mods:
            for imp in imports_of(ROOT / m["file"]):
                dest = mod_to_file(imp)
                if dest in files:
                    es.append((m["file"], dest))
        name = f"chapter{c['id']}"
        write_dot(name, ns, es)
        names.append(name)
    return names


def listing_block(rel: str) -> str:
    src = (ROOT / rel).read_text(encoding="utf-8")
    body = sanitize_listing(src)
    if r"\end{lstlisting}" in body:
        raise SystemExit(f"{rel} contains end listing")
    return "\\begin{lstlisting}[style=leanbox]\n" + body + "\n\\end{lstlisting}\n"


def quote_box(q: dict | None) -> str:
    if not q:
        return ""
    return (
        "\\begin{sourcequote}{" + q["cite"] + "}\n"
        + q["text"] + "\n"
        + "\\end{sourcequote}\n"
    )


def build_tex() -> None:
    diagrams()
    front = (ROOT / "Writeup" / "front.tex").read_text(encoding="utf-8")
    parts = [front]
    parts.append("\\section{Library root}\n")
    parts.append(
        "The file \\texttt{ImOdLc.lean} imports every module of the library. "
        "It declares no mathematical content of its own.\n"
    )
    parts.append(
        "\\textbf{\\href{" + GITHUB + "ImOdLc.lean}{ImOdLc.lean}}\n"
    )
    parts.append(listing_block("ImOdLc.lean"))

    current = None
    fig_done = set()
    for m in MODULES:
        if m["chapter"] != current:
            current = m["chapter"]
            ch = next(c for c in CHAPTERS if c["id"] == current)
            parts.append(f"\\section{{{ch['id']}. {ch['title']}}}\n")
            parts.append(ch["blurb"] + "\n")
            fig = f"chapter{current}"
            if (FIG / f"{fig}.png").exists():
                parts.append(
                    "\\begin{figure}[H]\\centering\n"
                    f"\\includegraphics[width=\\textwidth,height=0.82\\textheight,keepaspectratio]{{figures/{fig}.png}}\n"
                    f"\\caption{{Import graph for {ch['short']}. An arrow from $A$ to $B$ means that $A$ imports $B$.}}\n"
                    "\\end{figure}\n"
                )
                fig_done.add(fig)
        parts.append(f"\\subsection{{{m['title']}}}\n")
        parts.append(quote_box(m.get("quote")))
        parts.append("\\ai\n")
        parts.append(m["expo"] + "\n")
        parts.append(
            "\\textbf{\\href{" + GITHUB + m["file"] + "}{" + m["file"].replace("_", "\\_") + "}}\n"
        )
        parts.append(listing_block(m["file"]))

    parts.append("\\section{References}\n")
    parts.append("\\nocite{*}\n\\bibliographystyle{plainnat}\n\\bibliography{references}\n")
    parts.append("\\end{document}\n")

    preamble = (ROOT / "scripts" / "tex_preamble.tex").read_text(encoding="utf-8")
    # Inline lstlean so the Hexagon package needs no subdirectory.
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
