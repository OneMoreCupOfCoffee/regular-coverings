# Few distinct chains in regular coverings of minimal LYM orders

[**Nicholas Beauchamp**](https://orcid.org/0009-0003-4940-3863) · Research preprint · 18 December 2026 · [Version 2](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/tag/v2)

[Read the paper](paper/regular-coverings.pdf) · [TeX source](paper/main.tex) · [Lean supplement](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/download/v2/regular-coverings-lean-supplement.zip) · [Reproduction guide](REPRODUCTION.md)

## How many different paths are necessary?

Consider two starting points, one middle point and two destinations. Every route passes through the middle. Suppose that each starting point and each destination must be used twice.

You could use each of the four routes once. You could also pair the first start with the first destination and the second start with the second destination, then use each route twice. Both schedules use every edge twice. One needs four distinct routes and the other needs two.

A regular covering is a nonempty collection of full chains through a ranked order, with repetitions allowed. Each chain visits one point on every rank. Within each rank, all points receive the same number of visits. The **support** counts how many different chains occur.

## The result

[West, Harper and Daykin, page 308 (1983)](https://dwest.web.illinois.edu/pubs/normatch.pdf#page=8) asked whether the smallest possible support can be computed efficiently. Theorem 1 proves that deciding whether at most $k$ distinct chains suffice is NP-complete even for minimal three-rank Lubell–Yamamoto–Meshalkin (LYM) orders with rank sizes $m,m+1,m$. The result holds with arbitrary repetitions and when the total number of chains, counted with repetitions, must be as small as possible.

The construction uses two trees. Once the total number of chains is fixed, the trees determine how often each edge is used. Every middle point except the root has a single incoming or outgoing edge. The edge counts then determine how many copies of each route pass through that point. At the root, a table records how each incoming count is divided among the outgoing edges.

[Vatinlen and coauthors, Appendix A](https://doi.org/10.1016/j.ejor.2006.05.043) used the same local flows to encode 3-Partition. Here the two trees force those flows from the uniform visit counts in a minimal LYM order. The number of distinct routes away from the root is fixed.

The worked example compares two orders that both require at least 702 chains when repetitions count. One needs 76 distinct chains, the other 77. Theorem 4 gives a formula for the minimum on all minimal three-rank LYM orders and a polynomial-time test for equality in the upper bound of West, Harper and Daykin.

## Where to find the proof

| Question | Lean source |
| --- | --- |
| What counts as a feasible covering in the two-tree construction? | [Review.minimumTotal and Review.anyTotal](formal/Question.lean) |
| How do the lists produce the trees and the 3-Partition threshold? | [Review.first through Review.fourth](formal/Link.lean), combined in [Review.certified](formal/Seal.lean) |
| How does scale one correspond to the least possible total? | [Review.minimum_direct and Review.minimum_attained](formal/Minimum.lean) |

The ranked-order interpretation, the LYM and deletion arguments, the complexity analysis and Theorem 4 are written proofs. Section 7 details the scope of the formalization.

## Repeat the examples

From the repository root, use Python 3.11 or later.

~~~sh
python -I -B verify.py audit
python -I -B checks/test_height.py
python -E -s -B checks/exhaust.py
~~~

The first command checks file integrity and imports. The second reproduces the examples and checks 136 small multisets. The last checks 28,251 labelled diagrams with at most four points per rank. In 4,334 of them the upper bound is attained. The optional optimization experiments are described separately in the reproduction guide.

The [reproduction guide](REPRODUCTION.md) describes how to rebuild the Lean proofs and run a second proof checker. The [release](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/tag/v2) contains a PDF, the TeX source archive, the standalone Lean supplement and file hashes. To rebuild the PDF, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in the paper directory.

## Version history

The revision explains the choice of the threshold and gives an example separating the decision problem from the test for equality. The mathematical results and Lean sources are unchanged.

[Version 1 on GitHub](https://github.com/OneMoreCupOfCoffee/regular-coverings/releases/tag/v1) · [Version 1 on Hexagon](https://hexagonmath.org/abs/2612.03875v1)

## Corrections and attribution

Please [open an issue](https://github.com/OneMoreCupOfCoffee/regular-coverings/issues) with the paper version and page or theorem number. For a reproduction problem, include the command, software versions and the first error. Remove personal paths and credentials before posting.

Nicholas Beauchamp directed the investigation of how to represent complete histories and requested formal verification. OpenAI Codex developed the construction, proofs, formalization and computational checks, reviewed the literature and drafted and revised the paper. Anthropic Claude reviewed earlier drafts and reported checking the exported reduction with Nanoda.

AI generated most of the text. For the original submission, Nicholas Beauchamp reported that no human had both checked and understood any part of the mathematical contribution. This preprint has not been peer reviewed.

The [notices](notices/) give the source revisions and terms for third-party materials. This release specifies no separate open-source license for the original code.
