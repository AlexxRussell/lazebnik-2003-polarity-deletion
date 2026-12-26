# Independent finite checks

The [general theorem](../lean/src/Lazebnik.lean) has a counting proof. These separate checks test the numerical threshold, the deletion construction and the signs of the identities. None are premises of the Lean proof.

## Reproduce

Run in this directory with Python 3.10 or later. The first two commands need only the standard library. The third command also needs [drat-trim](https://github.com/marijnheule/drat-trim). Replace the example path with the path to that executable.

```sh
python3 -B verify_lines.py lines.json
python3 -B controls.py polarities.json
python3 -B controls.py witnesses.json --drat-trim /path/to/drat-trim
```

The first command checks the polar lines for orders 7 and 9 directly. The remaining two compare their results with the supplied JSON files and exit unsuccessfully on any discrepancy. The accompanying [control record](../verification/controls.json) covers both ordinary and optimized Python (`-B` and `-B -O`). To replay a saved proof, the SAT solver itself is unnecessary.

## The examples on 56 and 90 vertices

[lines.json](lines.json) contains two complete incidence lists. In the list for q, the row at index i gives the points on the polar line of i. Labels start at zero. To recover the graph, join i to j when j belongs to row i and i ≠ j. Delete any point i whose own row contains i.

[verify_lines.py](verify_lines.py) checks reciprocal incidence, line sizes, unique intersections and the number of absolute points. For every deletion it recounts the edges and checks that every unordered pair is joined by at most one two-edge path. No field arithmetic is needed. This rechecks 18 of the 109 deletions below. All 120 damaged inputs were rejected in the [mutation test](../verification/lines.json).

| Order | Points before | Choices of deleted point | Points after | Edges after |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 57 | 8 | 56 | 217 |
| 9 | 91 | 10 | 90 | 441 |

## SAT certificates

| q | Vertices | Attained | One edge more |
| --- | ---: | ---: | ---: |
| 2 | 6 | 7 | 8 impossible |
| 3 | 12 | 21 | 22 impossible |

The encoding in [small.py](small.py) uses one Boolean variable per unordered pair, in lexicographic order. Each four-set has three possible undirected cycles. For each, a clause forbids its four edges together, regardless of the other two edges. A threshold circuit counts edges. Its update for at least k edges is the previous at-least-k value or the conjunction of the new edge and the previous at-least-(k−1) value. Four clauses enforce each equivalence.

Relabelling justifies the symmetry constraints. Give a maximum-degree vertex label zero. Put its neighbours first. Their induced graph is a matching together with isolated vertices, since two edges meeting there give a four-cycle through zero. Put consecutive matched pairs first, then the isolates. Each remaining vertex has at most one common neighbour with zero. Sort these vertices by the index of that neighbour, placing those without one last. Every admissible unlabelled graph has such a labelling.

The `plus0` files are at the proposed maximum. The `plus1` files ask for at least one more edge. [check_models.py](check_models.py) regenerates all four formulas, checks the saved assignments clause by clause, reconstructs the two graphs and checks every pair for at most one common neighbour. It checks each negative answer with the corresponding binary DRAT trace. The standalone solver driver in `small.py` writes fresh solver files and needs Orchestrator. Use the commands above to preserve the saved artifacts.

## Explicit polarity graphs

[polarities.py](polarities.py) constructs the dot-product polarity on projective points over fields of orders 2, 3, 4, 5, 7, 8, 9, 11, 13, 17 and 19. The extension fields use the moduli x²+x+1, x³+x+1 and x²+1 over their respective prime fields. The program checks 109 individual deletions, one for each absolute point, including the neighbourhood packing used to add the point back.

For one deletion at each order, it recomputes the signed row and commutator identities from adjacency. The deficit sum in these actual examples is 2q. The counterexample argument in the manuscript starts at one additional edge and has deficit sum 2q−2. A star on the same number of vertices separately tests negative deficits.
