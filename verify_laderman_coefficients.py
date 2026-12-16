#!/usr/bin/env python3
"""Verify the Laderman coefficients against all 729 Brent equations.

Convention (0-based array indices):
    sum_alpha U_alpha[p][q] * V_alpha[r][s] * W_alpha[t][u]
is 1 if q == r, t == p and u == s, and 0 otherwise.  This is the tensor
sum_{i,j,k} e_ij (x) e_jk (x) e_ik, with output C[t][u] obtained from
W_alpha[t][u] times the corresponding products of linear forms in A and B.
"""

import json
import sys
from pathlib import Path


def fail(message):
    print(f"FAIL: {message}", file=sys.stderr)
    return 1


def main():
    here = Path(__file__).resolve().parent
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "laderman_coefficients.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    terms = data.get("terms")

    if not isinstance(terms, list) or len(terms) != 23:
        return fail(f"expected exactly 23 terms, found {len(terms) if isinstance(terms, list) else type(terms).__name__}")

    nonzero = 0
    for alpha, term in enumerate(terms, start=1):
        if set(term) != {"U", "V", "W"}:
            return fail(f"term {alpha}: expected keys U, V, W; found {sorted(term)}")
        for name in ("U", "V", "W"):
            matrix = term[name]
            if (
                not isinstance(matrix, list)
                or len(matrix) != 3
                or any(not isinstance(row, list) or len(row) != 3 for row in matrix)
            ):
                return fail(f"term {alpha} {name}: expected a 3x3 matrix")
            for row in matrix:
                for value in row:
                    if not isinstance(value, int) or isinstance(value, bool):
                        return fail(f"term {alpha} {name}: non-integer coefficient {value!r}")
                    if value not in (-1, 0, 1):
                        return fail(f"term {alpha} {name}: coefficient {value} is outside {{-1, 0, 1}}")
                    nonzero += value != 0

    mismatches = []
    for p in range(3):
        for q in range(3):
            for r in range(3):
                for s in range(3):
                    for t in range(3):
                        for u in range(3):
                            value = sum(
                                term["U"][p][q] * term["V"][r][s] * term["W"][t][u]
                                for term in terms
                            )
                            target = 1 if (q == r and t == p and u == s) else 0
                            if value != target:
                                mismatches.append(((p, q, r, s, t, u), value, target))

    if mismatches:
        print(f"FAIL: {len(mismatches)} of 729 entries mismatch", file=sys.stderr)
        for entry in mismatches[:20]:
            print(f"  index={entry[0]} value={entry[1]} target={entry[2]}", file=sys.stderr)
        return 1

    declared_nonzero = data.get("nonzero_coefficients")
    if declared_nonzero is not None and declared_nonzero != nonzero:
        return fail(f"declared nonzero_coefficients={declared_nonzero}, computed {nonzero}")

    print(
        "PASS: 23 terms; all 729 tensor entries match "
        f"sum e_ij tensor e_jk tensor e_ik; {nonzero} nonzero coefficients, all in {{-1,0,1}}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
