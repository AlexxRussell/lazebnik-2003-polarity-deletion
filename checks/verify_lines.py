"""Check the q=7 and q=9 examples directly, using only incidence lists and integer counts."""
from itertools import combinations
import json
import sys


def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("Repeated key")
    return obj


def verify(q, rows):
    n = q*q + q + 1
    if type(rows) is not list or len(rows) != n:
        return False
    for row in rows:
        if type(row) is not list or len(row) != q+1:
            return False
        if any(type(j) is not int or not 0 <= j < n for j in row):
            return False
        if sorted(set(row)) != row:
            return False
    lines = [set(row) for row in rows]
    if any(i not in lines[j] for i, line in enumerate(lines) for j in line):
        return False
    if any(len(U & V) != 1 for U, V in combinations(lines, 2)):
        return False
    absolute = [i for i, line in enumerate(lines) if i in line]
    if len(absolute) != q+1:
        return False
    # For each deletion remove loops and that point, then count edges and
    # unordered two-edge paths directly. A repeated endpoint pair gives a C4.
    for x in absolute:
        edges, pairs = set(), set()
        for i, line in enumerate(lines):
            if i == x:
                continue
            ns = sorted(line - {i, x})
            edges.update((i, j) for j in ns if i < j)
            for pair in combinations(ns, 2):
                if pair in pairs:
                    return False
                pairs.add(pair)
        if len(edges) != {7: 217, 9: 441}[q]:
            return False
    return True


def closed(cert):
    if type(cert) is not dict or not set(cert) <= {"7", "9"}:
        return []
    return ["lines-" + str(q) for q in (7, 9) if verify(q, cert.get(str(q)))]


if __name__ == "__main__":
    if len(sys.argv) == 2:
        with open(sys.argv[1], encoding="utf-8") as handle:
            passed = closed(json.load(handle, object_pairs_hook=unique))
        if passed != ["lines-7", "lines-9"]:
            raise SystemExit("Missing or invalid polar lines")
        print("PASS. All 8 and 10 deletions give 217 and 441 edges, respectively, with no four-cycle.")
    elif len(sys.argv) == 1:
        # Orchestrator's isolated replay protocol.
        data = json.load(sys.stdin, object_pairs_hook=unique)
        print(json.dumps({"closed": closed(data["certificate"])}))
    else:
        raise SystemExit("Supply the incidence file")
