# Formalization and replay

The entry point is [Lazebnik.lean](src/Lazebnik.lean). There are 29 project modules and 12 unmodified modules from the public projective-plane-order proof. The mathematical statements can be read first in [DeletionQuestion.lean](src/DeletionQuestion.lean). That file imports only Mathlib. It uses doubled natural-number identities so truncation cannot weaken the targets.

## Theorems

| Declaration in the Deletion namespace | Meaning |
| --- | --- |
| `lazebnik_upper` | The upper bound at q² + q for every integer q ≥ 2 |
| `lazebnik_prime_power` | The exact extremal number at all prime powers |
| `lazebnik_deletion` | Extremality of the induced complement of any vertex of degree q in a C₄-free graph meeting the full-order edge count |
| `lazebnik_absolute` | Deletion of any absolute point from any orthogonal polarity given by its polar lines |
| `lazebnik_field` | The same deletion result directly on the finite-field graph of Qiao, Lu and Ying |
| `checked_upper`, `checked_sharp`, `checked_delete` | Proofs of the independently stated doubled contracts |
| `samples` | The exact values 217 and 441 at 56 and 90 vertices |

The two graph-level conclusions use Mathlib’s `SimpleGraph.extremalNumber` and `IsExtremal`. The latter concerns `G.induce {x}ᶜ`. Thus the vertex is removed. A copy of `SimpleGraph.cycleGraph 4` may have chords.

## Proof map

| Part of the manuscript | Modules and selected declarations |
| --- | --- |
| Counting convention and signed deficits | `Counts`, `Frame`, `Incidence`. The structure `Deletion.Frame` stores exactly the symmetric loopless neighbourhoods, codegree bound, order, deficit mass and q ≥ 2. See `row`, `commute` and `flow`. |
| Degree bound, Lemma 2 | `Pairs`, `Tangent`, `Parity`, `Split`, `Limit`, `Demand`, `Cap`. See `lower`, `high_count`, `demand`, `cap` and `odd`. |
| Private neighbours, Lemmas 3 and 4 | `Layers`, `Private`, `Raw`, `Pencil`. See `ff`, `fl`, `g_identity`, `raw`, `weighted`, `pencil_disj`, `Jdisj` and `JY`. |
| Two covers, Lemmas 5 and 6 | The lemma `two_covers` in `Incidence`, followed by `Propagation`, `Double`, `Overlap`, `Four`. The last three handle the putative pair with a unit endpoint. |
| Uncovered vertices, Lemmas 7 and 8 | `Extra`, `ExcessBound`, `Heavy`, `Balance`. See `Ebound`, `heavy`, `Hbound`, `D0_bound` and `D0_lower`. |
| Addition of the last vertex | `Extension` proves `Deletion.Frame.extension`. In `Graph`, `thin_to` chooses a subset of edges, `board` constructs the frame, and `extend_free` and `extend_edges` check the extended graph on `Option V`. |
| Reduction and construction | `Reduction` and `Realization` give implications from the full-order bound and the finite-field lower bound. `PolarLines` derives graph properties from incidence alone. `Lazebnik` supplies the proven full-order theorem to discharge the premise. |

In `PolarLines`, a point labels its polar line. The assumptions are the point count, line size, reciprocal incidence, unique intersection of different polar lines and exactly q + 1 self-incidences. No graph degree or extremal inequality is part of these hypotheses. The realization `fieldPlane` and equality `fieldGraph` connect this description to a concrete graph.

## External inputs

* Stock Lean and leanchecker 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
* Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. All nine package revisions and all 41 Lean source hashes are listed in [lock.json](lock.json).
* Chengshuo Qiao, Zhijun Lu and Qirui Ying, [The Proof of the Erdős Conjecture on Quadrilateral-Free Graphs of Projective-Plane Order](https://github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order/tree/3ceca8bca13276d9f3284bd05bf27c73d6a524ed), commit `3ceca8bca13276d9f3284bd05bf27c73d6a524ed`. The verifier reads only the twelve Lean modules in their ErdosC4 directory. It checks each source by SHA-256 and rebuilds every module. The upstream audit script is unnecessary. The upstream sources are available separately from their authors.

## Reproduction

Run from the directory that contains this README. The verifier is offline. It needs Python 3.10 or later, git, a stock toolchain and the pinned Lake package checkouts with their cached Mathlib artifacts. The default paths use an existing installation and an adjacent private source cache. The compact ZIP omits the upstream archive. Supply it explicitly when replaying from that ZIP.

```sh
python3 -B verify.py --receipt ../lazebnik-replay.json
```

For a separate installation, download the [pinned source archive](https://codeload.github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order/tar.gz/3ceca8bca13276d9f3284bd05bf27c73d6a524ed). The original archive digest is in `lock.json`. A different gzip packing is accepted only if every required Lean source digest matches. Install `leanprover/lean4:v4.33.1` and run `lake exe cache get` in the upstream `lean` directory, with its original manifest. To run the verification, substitute the corresponding paths below. Use a new receipt path.

```sh
python3 -B verify.py \
  --archive /path/to/qly.tar.gz \
  --packages /path/to/upstream/lean/.lake/packages \
  --toolchain /path/to/leanprover--lean4---v4.33.1 \
  --receipt /path/to/new-replay.json
```

The driver checks the Lean release and commit. For macOS on Apple silicon it also requires the locked executable and shared library hashes. Other platforms record their native executable hashes. It creates an empty build directory, checks source hashes and imports, rejects restricted tokens, compiles each module with `-t0 -j2 -DwarningAsError=true`, validates every axiom report and runs `leanchecker -v` on each module separately. Finally it runs `leanchecker -v --fresh Lazebnik` to replay all imported and local declarations from an empty environment. This last stage also replays Mathlib and can take significantly longer than the proof itself.

The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The receipt is written only after every check succeeds and the inputs have been rechecked. The `--prepare` option checks inputs alone, produces no receipt and does not count as verification. For retained objects use `--keep` with a new, nonexistent directory. No project object files are supplied in the archive.
