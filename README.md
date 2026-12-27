# Deleting an Absolute Point from an Orthogonal Polarity Graph (Lazebnik, 2003)

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25671463](https://doi.org/10.5281/zenodo.25671463)

[Read the paper (PDF)](paper/deletion.pdf) · [LaTeX source](paper/deletion.tex) · [Inspect the Lean statements](lean/src/DeletionQuestion.lean) · [Lean reproduction guide](lean/README.md) · [Exact small checks](checks/README.md) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In 2003, Felix Lazebnik asked whether removing a vertex of degree $q$ (an absolute point) from an orthogonal polarity graph of order $q^2 + q + 1$ leaves an extremal four-cycle-free graph on $q^2 + q$ vertices. Firke, Kosek, Nash, and Williford (2013) proved the even-$q$ case and posed the general upper bound; Chen, Zhang, and Zhang (2025, Problem 7.1) recorded the odd-$q$ case as open.

We answer this affirmatively for **every integer $q \ge 2$** (both odd and even):

$$\operatorname{ex}(q^2 + q, C_4) \le \frac{1}{2} q(q + 1)^2 - q.$$

Equality holds whenever a projective plane of order $q$ admits an orthogonal polarity, in particular for every prime power $q$. Explicit constructions give $\operatorname{ex}(56, C_4) = 217$ and $\operatorname{ex}(90, C_4) = 441$.

## Proof Idea

Assume a counterexample exists with exactly one edge above the proposed bound. Signed degree-deficit counts first force every vertex to have degree at most $q + 1$. Marking each lower-degree vertex that is the unique lower-degree neighbor of some vertex of degree $q + 1$ yields a set of vertices with pairwise disjoint open neighborhoods. Comparing two covers of the missed-pair set proves that at least $q$ marked vertices must exist. Adjoining one new vertex adjacent to $q$ marked vertices preserves the $C_4$-free property while beating the projective-plane-order extremal bound by one edge, yielding a contradiction.

## Formal Verification (Stock Lean 4.33.1)

The full counting proof and finite-field realization are formally verified in unmodified stock Lean `4.33.1` across 29 project modules in `lean/src/` (together with the 12 pinned upstream modules for the projective-plane-order bound of Qiao, Lu, and Ying, rebuilt from source and checked without axioms beyond `propext`, `Classical.choice`, and `Quot.sound`). See [lean/README.md](lean/README.md) and [verification/RefereeIndependentCheck.lean](verification/RefereeIndependentCheck.lean).

## Acknowledgements and Use of Automated Tools

The author directed the investigation, verification, and presentation and takes full responsibility for all mathematical arguments, formal statements, and citations. Automated tools, including language models, were used to assist with proof search, exposition, and Lean 4 formalization. The accompanying verification record specifies the scope of the independent checks performed with unmodified stock Lean 4.33.1.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for original Lean 4 formalization and verification code.
