# Few distinct chains in regular coverings of minimal LYM orders

[**Nicholas Beauchamp**](https://orcid.org/0009-0003-4940-3863) · Research preprint · 18 December 2026 · [Version 1](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/tag/v1)

[Read the paper](paper/regular-coverings.pdf) · [TeX source](paper/main.tex) · [Lean supplement](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/download/v1/regular-coverings-lean-supplement.zip) · [Reproduction guide](REPRODUCTION.md)

## What makes the choice hard?

Give every complete path through three levels an integer multiplicity, possibly zero. Within each level, every point must be visited equally often. The total number of visits must be positive. How few **different paths** can do the job?

[West, Harper and Daykin, page 308 (1983)](https://dwest.web.illinois.edu/pubs/normatch.pdf#page=8) asked about computing this minimum efficiently. Theorem 1 proves NP-completeness of deciding whether at most $k$ distinct chains suffice, even for minimal LYM orders with rank sizes $m,m+1,m$. This holds both when the total is unrestricted and when it must be the least possible.

## What the two trees do

Uniform visits force all adjacent flows. At every middle point except one, the incoming and outgoing copies can be paired in only one way. At the last point, choosing the smallest support is a transportation problem. [Vatinlen and coauthors, Appendix A](https://doi.org/10.1016/j.ejor.2006.05.043) used the same local flows for a reduction from 3-Partition. The two trees realize those flows inside a minimal LYM order and fix the support cost everywhere else.

The example on page 5 compares two orders of the same rank sizes and the same least total of 702. One needs 76 distinct chains and the other needs 77. Theorem 4 gives a formula for every minimal three-rank LYM order and a polynomial-time test for equality in the upper bound of West, Harper and Daykin.

## What to check

Read [the formal model](formal/Question.lean), [the certified reduction](formal/Seal.lean) and [the least-total proof](formal/Minimum.lean). Lean covers the finite incidence reduction and the least-total identification for the constructed family. The ranked-order interpretation, LYM and deletion arguments, complexity analysis and Theorem 4 are written mathematics. Section 7 gives the precise division.

~~~sh
python -I -B verify.py audit
python -B checks/exhaust.py
~~~

These commands inspect the source files and run exact checks on 28,251 small labelled diagrams. The [reproduction guide](REPRODUCTION.md) separates the numerical optimization experiments from the exact checks and describes how to rebuild and replay both formal exports.

## Release and attribution

Run the quick checks from the repository root with Python 3.11 or later. To rebuild the paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice in the paper directory. The [release](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/tag/v1) includes the PDF, a single-file TeX archive, a standalone Lean supplement with proof exports, and SHA-256 digests. The [notices](notices/) identify upstream dependencies and their terms.

Nicholas Beauchamp directed the investigation of how to represent complete histories and requested formal verification. OpenAI Codex developed the construction, proofs, formalization and checks, reviewed the literature and drafted and revised the manuscript. Anthropic Claude reviewed earlier drafts and reported checking the reduction export with Nanoda.

The text is primarily AI-generated. The contributor reported no portion of the mathematical contribution both checked and understood by a human at initial release. The formal checks apply to the stated Lean results. Independent specialist review and priority assessment remain open.
