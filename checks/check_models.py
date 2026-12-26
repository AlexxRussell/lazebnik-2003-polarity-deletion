"""Verify saved small-graph models and compare the regenerated CNFs, offline."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess
from small import formula


def require(ok):
    if not ok:
        raise ValueError("Independent control failed")


def check(root, q, tool):
    n = q*(q+1)
    edges = list(combinations(range(n), 2))
    exact = q*(q+1)**2 // 2 - q
    with TemporaryDirectory() as folder:
        tmp = Path(folder) / "test.cnf"
        for delta in [0, 1]:
            cnf = root / f"q{q}_plus{delta}.cnf"
            require(formula(q, delta, tmp) == exact + delta)
            require(tmp.read_bytes() == cnf.read_bytes())
            record = json.loads(cnf.with_suffix(".txt").read_text())
            if delta:
                require(record["verdict"] == "UNSAT" and record["proof_checked"] is True)
                require(cnf.with_suffix(".drat").is_file())
                if tool:
                    p = subprocess.run([tool, cnf.name, cnf.with_suffix(".drat").name, "-t", "60"],
                                       cwd=root, text=True, capture_output=True, timeout=75)
                    require("s VERIFIED" in p.stdout.splitlines() and p.returncode == 0)
                continue
            require(record["verdict"] == "SAT" and record["model_checked"] is True)
            true = set(record["true"])
            lines = cnf.read_text().splitlines()
            _, _, nv, nc = lines[0].split()
            require(len(lines) == int(nc) + 1 and 0 < min(true) <= max(true) <= int(nv))
            for row in lines[1:]:
                clause = list(map(int, row.split()))
                require(clause[-1] == 0 and 0 not in clause[:-1])
                require(any((abs(v) in true) == (v > 0) for v in clause[:-1]))
            graph = [set() for _ in range(n)]
            chosen = [edge for v, edge in enumerate(edges, 1) if v in true]
            for i, j in chosen:
                graph[i].add(j)
                graph[j].add(i)
            require(len(chosen) == exact)
            require(all(len(graph[i] & graph[j]) <= 1 for i, j in edges))
    return {"q": q, "vertices": n, "edges": exact, "witness": [list(e) for e in chosen],
            "regenerated_cnfs": 2, "drat_rechecked": bool(tool)}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--drat-trim", type=Path)
    args = ap.parse_args()
    exe = args.drat_trim.resolve() if args.drat_trim else None
    print(json.dumps([check(Path(__file__).resolve().parent, q, exe) for q in (2, 3)]))
