"""Compare independent finite controls with the saved data."""
import argparse
import json
from pathlib import Path
import check_models
import polarities

root = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path)
    ap.add_argument("--drat-trim", type=Path)
    args = ap.parse_args()
    expected = json.loads(args.data.read_text())
    coverage = []
    if args.data.name == "witnesses.json":
        if not args.drat_trim:
            raise SystemExit("Supply --drat-trim to check the UNSAT certificates.")
        data = [check_models.check(root, q, args.drat_trim.resolve()) for q in (2, 3)]
        for item in data:
            coverage.extend([f"q{item['q']}-model", f"q{item['q']}-drat"])
    elif args.data.name == "polarities.json":
        cases = [polarities.verify(p, f) for p, f in polarities.FIELDS]
        data = {"checked": cases, "total_deletions": sum(c["deletions"] for c in cases),
                "result": "PASS"}
        coverage = [f"polarity-{item['q']}" for item in cases]
    else:
        raise SystemExit("Unrecognized control set")
    if data != expected:
        raise SystemExit("Saved answers differ from the direct check")
    print(json.dumps({"covered_lemmas": coverage, "data": data}, sort_keys=True))


if __name__ == "__main__":
    main()
