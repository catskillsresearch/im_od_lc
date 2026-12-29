# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the notes.
- Formalization: Claude Code (VS Code extension 2.1.358, command line 2.1.335), in one session. The model of the main session and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, commit `0d03686`.
- Review: no person has reviewed the statements or the proofs. Sub-agents other than the writers (Claude Opus 5.6) checked the statements, the proofs, the findings and the account of the literature.

## First formalization (2026-12-26)

The main session also took the decisions that the procedure leaves to the author, such as which claims stay open.

How it was made:

- The main session read the notes, made the inventory of their definitions, claims and citations, and wrote the routes of the proofs by hand, because no TeX source is public. It built on [lean4-set-model](https://github.com/vltanh/lean4-set-model), [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) and [lean4-cover-exacting-cardinals](https://github.com/vltanh/lean4-cover-exacting-cardinals).
- The main session wrote the core of Section 6 (covers, approximation, the Definability and Universality Theorems, weak extender models), Theorem 5.3, the axiom of choice in `L(Γ^∞, ℝ)`, the Challenge and the Solution.
- Sub-agents wrote the statements and proofs of the other parts, one range of the notes each: HOD and Vopěnka's theorem, large cardinals and stationary sets, extenders and the HOD Dichotomy Theorem, `∞`-Borel sets, universally Baire sets, the Sealing Theorem, stationary towers, projective sealing, Bukovský's theorem and forcing, Goldberg's inner models, class forcing with Magidor's theorem and the consistency of `V = HOD` with an extendible cardinal, Axiom I₀, Theorem 6.67, and the claims in the running text of Section 6.
- For the longer arguments that the notes do not give, a sub-agent first wrote a plan on paper, and the main session checked it before the Lean proof was written.
- Sub-agents that had not written them compared the statements with the notes, section by section. They found no false statement in the finished part, and they found claims without a statement, which were then added.
- Sub-agents compared the proofs with the arguments of the notes. Departures without a sufficient reason were replaced by the argument of the notes, and the first proofs were kept as separate theorems.
- One sub-agent searched the literature for the report, and another checked its account against the sources.
- After each group of later results, a sub-agent that had not written them compared them with the notes: the statements, the docstrings, the arguments, the numbered citations, and the findings and tables of the report. It found no false or vacuous theorem in these rounds. Its corrections of docstrings, citations and the report were applied.
- The proof of AD⁺ from ZF and `AD_ℝ` had a referee of its own, a sub-agent that checked the definitions, the argument and the literature.
- The main session ran the build, the audit, the route check and Comparator on the final commit.

Figures, from the start (2026-12-26 11:44 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26 20:22 PST):

| Figure | Value |
| --- | --- |
| Elapsed time | 8.65 hours, waiting included |
| Sub-agents | 28, at most 16 at the same time, resumed 30 times |
| Working time of the sub-agents, added up | 45.8 hours |
| Tool calls | 1,131 in the main session, 9,150 in the sub-agents |
| Model calls, all to `claude-opus-5-6` | 810 in the main session, 6,672 in the sub-agents |
| Output tokens | 1.54 million in the main session, 18.32 million in the sub-agents |
| Input tokens, without cache reads | 6.43 million in the main session, 67.30 million in the sub-agents |
| Cache reads | 181 million tokens in the main session, 1,391 million in the sub-agents |

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after that commit: the last comparison with its corrections, these credits, the publication and Palomar's preflight.

## Order of the dependencies (2026-12-26)

The author asked that a project use the formalizations of the works that its source cites, and that no project depend on the formalization of a later work. The main session:

- removed the dependencies on [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) (a preprint of 2026) and [lean4-cover-exacting-cardinals](https://github.com/vltanh/lean4-cover-exacting-cardinals), whose general lemmas moved to [lean4-set-model](https://github.com/vltanh/lean4-set-model);
- took from lean4-ultimate-l the definitions of the notes, the proof of the claim of Remark 4.4 on universally Baire sets that are not sealed, and the proof that Tower Sealing at a supercompact cardinal gives `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`, and proved Theorem 4.9(2) from the formalization of Steel's *The derived model theorem* ([lean4-steel2009](https://github.com/vltanh/lean4-steel2009));
- made Tower Sealing at supercompact cardinals a hypothesis of the theorems whose proofs use it;
- replaced the proofs of Theorem 4.10(1) and (2) by Corollary 3.11 of the formalization of Larson's *Six lectures on the stationary tower* ([lean4-larson2012](https://github.com/vltanh/lean4-larson2012)).

A Claude Opus 5.6 sub-agent then compared the statements that changed, their hypotheses and the documents with the notes (9.9 minutes, 94 tool calls, 0.31 million tokens). It read only: it did not run the build, the audit or Comparator, did not read the moved proofs line by line, and did not check the account of the literature again. It found no false, vacuous or circular statement. Its corrections to docstrings, page numbers and the documents were applied, and [`hodHypothesis_of_ultimateL_hod`](../../Woodin2019/Section5/UltimateLConjecture.lean#L101) has Theorem 2.6(2) as a named hypothesis.

| Figure | Value for the main session, from 20:31 to 22:05 PST, before that comparison |
| --- | --- |
| Elapsed time | 1.56 hours, waiting included |
| Tool calls | 234 |
| Model calls, all to `claude-opus-5-6` | 169 |
| Output tokens | 0.31 million |
| Input tokens, without cache reads | 1.67 million |
| Cache reads | 41 million tokens |
