#!/usr/bin/env python3
"""Verify claim-153: A2 forcing patterns including the sixth term.

Enumerates, for each direction partition of case A2 in the (15,5,1) y=1
branch (claims 146, 152), every beta support touching >=2 directions and
every sixth-term state (absent / alpha_6 parallel to one of the singular
directions / alpha_6 in a new direction), and checks:
  (1) forced c_s by the span criterion equals claim-152's classification;
  (2) c_6 is never forced;
  (3) pattern totals and forced-count distributions per partition;
  (4) two forced c's occur only with the sixth term absent;
  (5) eta-side compatibility: with >=2 support terms, the eta equation
      sum beta_s eta_s = const has rational solutions with every support
      eta_s nonzero (so forced c_s=0 is compatible with eta_s != 0, as
      (c_s, eta_s) != (0,0) requires).
Exact rational arithmetic; abstract linear algebra only.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import math
import random

PARTS = {
    "2+2+1": [0, 0, 1, 1, 2],
    "2+1+1+1": [0, 0, 1, 2, 3],
    "1+1+1+1+1": [0, 1, 2, 3, 4],
}
VEC = {0: (1, 0), 1: (0, 1), 2: (1, 1), 3: (1, 2), 4: (1, 3), "new": (2, 3)}
EXPECTED = {
    "2+2+1": (120, {0: 84, 1: 28, 2: 8}),
    "2+1+1+1": (150, {0: 117, 1: 24, 2: 9}),
    "1+1+1+1+1": (182, {0: 152, 1: 20, 2: 10}),
}


def in_span(v, vs):
    dirs = set()
    for w in vs:
        g = math.gcd(w[0], w[1])
        dirs.add((w[0] // g, w[1] // g))
    if len(dirs) >= 2:
        return True
    if not dirs:
        return False
    d = next(iter(dirs))
    return v[0] * d[1] == v[1] * d[0]


def classified_forced(dirs, support, state):
    """Claim-152 classification, restated."""
    supp_dirs = {dirs[i] for i in support}
    if len(supp_dirs) != 2:
        return set()
    out = set()
    for i in support:
        if sum(1 for j in support if dirs[j] == dirs[i]) != 1:
            continue
        other = next(d for d in supp_dirs if d != dirs[i])
        if state == "absent" or state == other:
            out.add(i)
    return out


def main():
    rng = random.Random(20261228)
    grand = Counter()
    for name, dirs in PARTS.items():
        cnt = Counter()
        total = 0
        for r in range(6):
            for support in combinations(range(5), r):
                if len({dirs[i] for i in support}) < 2:
                    continue
                states = ["absent"] + sorted(set(dirs)) + ["new"]
                for state in states:
                    total += 1
                    alphas = {i: VEC[dirs[i]] for i in support}
                    if state != "absent":
                        alphas[6] = VEC[state]
                    forced = {
                        i
                        for i in support
                        if not in_span(
                            alphas[i],
                            [alphas[j] for j in alphas if j != i],
                        )
                    }
                    assert forced == classified_forced(dirs, support, state), (
                        name, support, state, forced)
                    if 6 in alphas:
                        assert in_span(
                            alphas[6],
                            [alphas[j] for j in alphas if j != 6],
                        ), ("c_6 forced", name, support, state)
                    if len(forced) == 2:
                        assert state == "absent", (name, support, state)
                    cnt[len(forced)] += 1
                    grand[len(forced)] += 1
                    # (5) eta/c compatibility on random rational data:
                    # eta equation sum beta_s eta_s = const, all eta_s != 0.
                    beta = {i: Fraction(rng.randint(1, 5)) for i in support}
                    const = Fraction(rng.randint(-5, 5))
                    sup = list(support)
                    eta = {}
                    acc = Fraction(0)
                    for i in sup[:-1]:
                        eta[i] = Fraction(rng.randint(1, 7))
                        acc += beta[i] * eta[i]
                    last = sup[-1]
                    eta[last] = (const - acc) / beta[last]
                    if eta[last] == 0:  # perturb an earlier coordinate
                        i0 = sup[0]
                        eta[i0] += 1
                        eta[last] = (const - acc - beta[i0]) / beta[last]
                    assert all(v != 0 for v in eta.values())
                    assert sum(beta[i] * eta[i] for i in sup) == const
        exp_total, exp_cnt = EXPECTED[name]
        assert total == exp_total, (name, total)
        assert dict(cnt) == exp_cnt, (name, dict(cnt))
        print(f"{name}: patterns={total} forced 0/1/2 = "
              f"{cnt[0]}/{cnt[1]}/{cnt[2]}")
    assert dict(grand) == {0: 353, 1: 72, 2: 27}, dict(grand)
    print(f"total: patterns=452 forced 0/1/2 = "
          f"{grand[0]}/{grand[1]}/{grand[2]}")
    print("PASS")


if __name__ == "__main__":
    main()
