"""The one-bit theorem as a game of responses, exactly.

Fractions only. A response is a nonzero rational multiplier; a symmetric law gives u and 1/u the
same weight. A responder answering s is paid the weight w(s) of its answer, against every
population; stability in such a game is a comparison of weights.

Checks:
1. Over 3000 seeded random symmetric laws on the atoms {1, -1, 2, 1/2, 3, 1/3, -2, -1/2}: whenever
   C > 1/2 and w(1) <= 1/2, harmonic conjugation (-1) is the strict maximum of w (so the unique
   evolutionarily stable response); at the sharp witness 1/2 d_2 + 1/2 d_{1/2} no response is a strict
   maximum and harmonic conjugation is paid 0.
2. Two responses, payoffs a < b: replicator steps multiply the odds by a/b exactly; from odds z0 the
   population is past the even mix (odds < 1) after n + 1 steps whenever (n + 1)(b - a) >= a z0; the
   population's collision probability s^2 + (1 - s)^2 is at least 1/2 along the run and the run
   crosses the even mix.
3. The coordination game (m + l, m, 1 - m, 1 - m + l): l^2 (p + q)^2 = (2C - 1)(p - q)^2 with
   C = m^2 + (1 - m)^2; at C = 1/2 the cross-ratio p/q is -1.
"""
from fractions import Fraction as F
import random, json, os, sys

PAIRS = [(F(1),), (F(-1),), (F(2), F(1, 2)), (F(3), F(1, 3)), (F(-2), F(-1, 2))]


def run():
    rng = random.Random(20261210)
    st = {"laws": 0, "below_one_bit_without_identity_majority": 0, "harmonic_not_strict_max": 0,
          "sharp_strict_max": 0, "odds_failures": 0, "crossing_failures": 0, "collision_below_half": 0,
          "runs_not_crossing": 0, "coord_tau_failures": 0, "one_bit_not_harmonic": 0}
    for _ in range(3000):
        ws = [F(rng.randint(0, 9)) for _ in PAIRS]
        ws[1] = F(rng.randint(0, 80))          # often a heavy harmonic weight
        total = sum(wt * len(p) for wt, p in zip(ws, PAIRS))
        if total == 0:
            continue
        w = {}
        for wt, p in zip(ws, PAIRS):
            for u in p:
                w[u] = wt / total
        st["laws"] += 1
        C = sum(x * x for x in w.values())
        if C > F(1, 2) and w[F(1)] <= F(1, 2):
            st["below_one_bit_without_identity_majority"] += 1
            if not all(w[F(-1)] > w[u] for u in w if u != -1):
                st["harmonic_not_strict_max"] += 1
    sharp = {F(2): F(1, 2), F(1, 2): F(1, 2), F(-1): F(0), F(1): F(0)}
    top = max(sharp.values())
    if sum(1 for v in sharp.values() if v == top) == 1:
        st["sharp_strict_max"] += 1
    # two responses
    for _ in range(300):
        a = F(rng.randint(1, 9), rng.randint(1, 5)); b = a + F(rng.randint(1, 9), rng.randint(1, 5))
        s = F(rng.randint(1, 99), 100)
        z0 = s / (1 - s)
        n = 0
        while (n + 1) * (b - a) < a * z0:
            n += 1
        crossed = False
        for k in range(n + 1):
            s2 = s * a / (s * a + (1 - s) * b)
            if s2 * (1 - s) * b != s * (1 - s2) * a:
                st["odds_failures"] += 1
            if s2 * s2 + (1 - s2) ** 2 < F(1, 2):
                st["collision_below_half"] += 1
            if s2 <= F(1, 2) < s or (s <= F(1, 2) and k == 0):
                crossed = True
            s = s2
        if not s / (1 - s) < 1:
            st["crossing_failures"] += 1
        if not crossed:
            st["runs_not_crossing"] += 1
    # coordination game
    for _ in range(300):
        m = F(rng.randint(0, 20), 20); l = F(rng.randint(1, 9), rng.randint(1, 4))
        p, q = (m + l) - (1 - m), m - (1 - m + l)
        C = m * m + (1 - m) ** 2
        if l * l * (p + q) ** 2 != (2 * C - 1) * (p - q) ** 2:
            st["coord_tau_failures"] += 1
        if C == F(1, 2) and p != -q:
            st["one_bit_not_harmonic"] += 1
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "response_game.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
