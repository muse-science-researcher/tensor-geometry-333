#!/usr/bin/env python3
"""Generate Lean definitions for Laderman's 23-term decomposition.

Reads laderman_coefficients.json (all 729 entries verified by
verify_laderman_coefficients.py) and prints a Lean snippet defining
ladermanA/B/C : Fin 23 -> Mat 3 ℤ, to be spliced into
lean/TensorGeometry.lean. Generating mechanically avoids transcription
errors; do not edit the generated coefficients by hand.

Convention (matches matMulTensor in TensorGeometry.lean):
  sum_alpha U_alpha[p][q] * V_alpha[r][s] * W_alpha[t][u]
    = 1 if q = r, t = p, u = s, else 0.
"""
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent


def mat_lean(m):
    rows = [", ".join(str(x) for x in row) for row in m]
    return "!![" + "; ".join(rows) + "]"


def def_lean(name, mats, comment):
    lines = [f"/-- {comment} -/", f"def {name} : Fin 23 → Mat 3 ℤ :="]
    body = ",\n    ".join(mat_lean(m) for m in mats)
    lines.append(f"  ![{body}]")
    return "\n".join(lines)


def main():
    data = json.loads((HERE / "laderman_coefficients.json").read_text())
    terms = data["terms"]
    assert len(terms) == 23, len(terms)
    for term in terms:
        for key in ("U", "V", "W"):
            m = term[key]
            assert len(m) == 3 and all(len(row) == 3 for row in m)
            assert all(x in (-1, 0, 1) for row in m for x in row)
    print(def_lean("ladermanA", [t["U"] for t in terms],
                   "Laderman `A`-form coefficient matrices `U_α`."))
    print()
    print(def_lean("ladermanB", [t["V"] for t in terms],
                   "Laderman `B`-form coefficient matrices `V_α`."))
    print()
    print(def_lean("ladermanC", [t["W"] for t in terms],
                   "Laderman output coefficient matrices `W_α`."))
    return 0


if __name__ == "__main__":
    sys.exit(main())
