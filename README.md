# Deleting an absolute point from an orthogonal polarity graph

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460)

For every integer $q\ge2$, the maximum number of edges in a simple graph on $q^2+q$ vertices without a four-cycle satisfies

$$\operatorname{ex}(q^2+q,C_4)\le \frac{q(q+1)^2}{2}-q.$$

Deleting any absolute point from an orthogonal polarity graph of order $q^2+q+1$ attains this bound. In particular, equality holds at every prime power. [The paper](https://doi.org/10.5281/zenodo.25671463) treats Lazebnik's deletion question, recorded in [Problem 7.1 of Chen, Zhang and Zhang](https://doi.org/10.11845/sxjz.2024006a).

## Four statements

The [Challenge](Challenge.lean) uses Mathlib's extremal number and induced graph. Four-cycles are forbidden as subgraphs, including copies with chords. The doubled counts avoid truncated subtraction or division.

* **`Deletion.upper_bound`** gives the bound at every integer order parameter $q\ge2$.
* **`Deletion.prime_power_equality`** proves sharpness for every prime power.
* **`Deletion.degree_q_deletion`** applies to any four-cycle-free graph of order $q^2+q+1$ with $q(q+1)^2/2$ edges. Deleting any degree-$q$ vertex leaves an extremal graph.
* **`Deletion.absolute_point_deletion`** starts with polar lines. The hypotheses describe their size, reciprocal incidence, unique intersection, the number of absolute points and the graph they define. The deleted point lies on its own polar line. The proof derives the graph properties from these assumptions.

## Proof and dependency

Thin a hypothetical counterexample to one edge above the bound. The [degree argument](PolarDeletion/Cap.lean) and [two covers](PolarDeletion/Incidence.lean) lead to [an extension](PolarDeletion/Extension.lean) by one vertex joined to $q$ vertices with pairwise disjoint open neighbourhoods. The [graph construction](PolarDeletion/Graph.lean) preserves four-cycle exclusion. This contradicts the upper bound at order $q^2+q+1$. [Reduction](PolarDeletion/Reduction.lean) also uses the finite-field construction for sharpness. [PolarLines](PolarDeletion/PolarLines.lean) derives the degree and edge counts directly from incidence.

The full-order bound and construction come from [Chengshuo Qiao, Zhijun Lu and Qirui Ying, Theorem 1.1](https://github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order/tree/3ceca8bca13276d9f3284bd05bf27c73d6a524ed). The [Lake configuration](lakefile.lean) pins their Git repository at `3ceca8bca13276d9f3284bd05bf27c73d6a524ed`. The `portPlaneOrder` target reads the twelve original `ErdosC4` sources and writes module-compatible copies to `.lake/build/generated/ProjectiveOrder`. The target makes the imports public, exposes the two helpers used by the polar row, imports the ordered ring instances for integers and updates the names of four lemmas. The original checkout stays unchanged, and the generated modules compile from source. Only the Solution uses this dependency. Its proof supplies the bound without an extra axiom or a corresponding hypothesis in the Challenge.

## Verification

This branch uses Lean 4.37.1. The committed manifest pins Mathlib v4.37.1. With Elan and Git installed, start from a fresh checkout on Linux with bubblewrap available and run as an ordinary user.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

[Challenge.lean](Challenge.lean) states the theorems independently. The four deliberate placeholders are confined to that file. [Solution.lean](Solution.lean) imports the [proof library](PolarDeletion.lean) and prints the axiom dependencies of each result. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [preflight workflow](.github/workflows/palomar.yml) runs the full Palomar mechanical check on pushes to this branch.

The [v1.0.0 release](https://github.com/AlexxRussell/lazebnik-2003-polarity-deletion/tree/v1.0.0) preserves the paper and original Lean 4.33.1 sources. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The code in this branch uses the [MIT licence](LICENSE). The archived paper retains its original licence.
