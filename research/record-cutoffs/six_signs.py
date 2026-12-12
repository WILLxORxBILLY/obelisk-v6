"""Exact finite checks for six_universal.md, using only Python's standard library."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from itertools import combinations, permutations, product

ROWS = tuple(range(6))
PERMS = tuple(permutations(ROWS))
C = F(735, 1000)
H = (5306, 3899, 3081, 2670, 3262, 4193)
MIN_WEIGHT = 1281
MIN_PAIR = 3675


def check(test, message):
    if not test:
        raise AssertionError(message)


def scalar():
    check(C / (5 + C) > F(MIN_WEIGHT, 10000), "minimum weight")
    check(C / 2 == F(MIN_PAIR, 10000), "minority weight")
    check(5 * MIN_WEIGHT + MIN_PAIR > 10000, "no singleton sign class")
    for d in ROWS:
        G = 10 - abs(5 - 2*d)
        h = 4*C / (G + C*C + (2*C if d >= 3 else 0))
        check(int(10000*h) == H[d], "pair weight")
    check(min(H[::2]) == H[2], "same parity")
    check(10000 - 2*H[4] - MIN_WEIGHT < 2200, "ordinary weight bound")
    check(5*F(5,100)**2 < 2*F(MIN_WEIGHT,10000)**2, "variance bound")
    check(3*C**3 + 12*C > 10, "cycle contradiction")


def moment():
    """Cover every possible minority weight by closed rational intervals."""
    g = 100000
    h = 10*H[2]
    start, stop = 10*MIN_PAIR, g-2*h
    check(stop-start == 1630, "interval count")
    for t in range(start, stop):
        q = g-t
        # In units of 1/g, round each square root up.
        b = F(q + isqrt(q*(q-2*h)) + 1, 2)
        l = F(2*(q+h) - isqrt(4*(q-h)**2 - 2*h*q) - 1, 4)
        u = t+1
        check(b < t and u < l, "moment interval")
        check(2*u - (u-b)*(l-u)/(l-b) < g*C, "moment gap")
    return stop-start


def paired(M, parity):
    return sum(parity[i] for i in M) % 2 == 0


def classify(cols):
    # Encode each row as a binary word. A 1 in a column denotes a negative sign.
    words = [sum(1 << k for k, col in enumerate(cols) if i in col) for i in ROWS]
    parity = [bin(w).count('1') % 2 for w in words]
    short = [u for u in cols if len(u) == 2]
    if any(paired(set(ROWS)-u, parity) for u in short):
        return "paired majority"
    for u, v in combinations(short, 2):
        if len(u & v) == 1 and paired(u ^ v, parity) and len(
                {parity[i] for i in set(ROWS)-u-v}) == 1:
            return "overlapping minorities"
    # Check sum_i (p_i + p_{perm(i)}) = 2 for all permutations.
    L = [[2*MIN_WEIGHT if i == j else H[bin(words[i]^words[j]).count('1')]
          for j in ROWS] for i in ROWS]
    for i,j in short:
        L[i][j] = L[j][i] = max(L[i][j], MIN_PAIR)
    for a,b,c,d,e,f in PERMS:
        if L[0][a]+L[1][b]+L[2][c]+L[3][d]+L[4][e]+L[5][f] > 20000:
            return "pair weight contradiction"
    if not short:
        for w in ROWS:
            # Negate columns to put w on the negative side, then remove w.
            edges = [(u if w in u else set(ROWS)-u)-{w} for u in cols]
            if all(sum(i in u for u in edges) == 2 for i in ROWS if i != w):
                # Distinct edges, all degrees two and five vertices force a five-cycle.
                return "five-cycle"
    raise AssertionError(("unresolved pattern", cols))


def energy():
    signs = (-1,-1,1,1,1)
    maxima = [-100]*6
    for bits in product((0,1), repeat=5):
        x = [a*b for a,b in zip(bits, signs)]
        e = sum((x[i]-x[i-1])**2 for i in range(5))//2
        n = bits.count(0)
        maxima[n] = max(maxima[n], e)
        check(e+sum(x) <= 5, "energy with singleton")
    check(maxima == [4,5,4,3,1,0], "cycle energy")
    return maxima


def main():
    scalar()
    print("Minority intervals", moment())
    cols = [frozenset(u) for n in (2,3) for u in combinations(ROWS,n)
            if n == 2 or 0 in u]
    check(len(cols) == 25, "sign columns modulo negation")
    counts = Counter(classify(pattern) for pattern in combinations(cols,5))
    check(sum(counts.values()) == 53130, "pattern count")
    print(dict(counts))
    print("Cycle energy by zero count", energy())


if __name__ == '__main__':
    main()
