"""Exact edge-form obstruction for three copies on a cubic Petersen network."""
from collections import Counter
from itertools import combinations


COORDINATES = list(combinations(range(6), 2))
STANDARD = sum(1 << j for j, (a, b) in enumerate(COORDINATES) if a // 2 == b // 2)
PETERSEN = ([(i, (i+1) % 5) for i in range(5)]
            + [(5+i, 5+(i+2) % 5) for i in range(5)]
            + [(i, i+5) for i in range(5)])


def wedge(a, b):
    def coefficient(i, j):
        return (((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1
    return sum(coefficient(i, j) << slot for slot, (i, j) in enumerate(COORDINATES))


def pairing(a, b):
    return sum((((a >> i) & (b >> (i+1))) ^ ((b >> i) & (a >> (i+1)))) & 1
               for i in (0, 2, 4)) % 2


def form_assignments(edges, planes, extensions, first_only=False):
    vertices = range(max(max(pair) for pair in edges) + 1)
    incidence = [[i for i, ends in enumerate(edges) if v in ends] for v in vertices]
    assert all(len(row) == 3 for row in incidence)
    initial = [0] * len(edges)
    for edge, axis in zip(incidence[0], (0, 2, 4)):
        initial[edge] = wedge(1 << axis, 2 << axis)
    visits = Counter()

    def count(labels):
        holes = [[e for e in row if labels[e] == 0] for row in incidence]
        pending = [(len(row), v) for v, row in enumerate(holes) if row]
        if not pending:
            return 1
        size, vertex = min(pending)
        visits[size] += 1
        remainder = STANDARD
        for e in incidence[vertex]:
            remainder ^= labels[e]
        if size == 1:
            candidates = [(remainder,)] if remainder in planes else []
        else:
            assert size == 2  # graph connected, starting from a completed root
            candidates = extensions[STANDARD ^ remainder]
        total = 0
        for values in candidates:
            updated = labels.copy()
            for edge, value in zip(holes[vertex], values):
                updated[edge] = value
            if any(updated[a] and updated[b] and updated[c] and
                   updated[a] ^ updated[b] ^ updated[c] != STANDARD for a, b, c in incidence):
                continue
            total += count(updated)
            if first_only and total:
                break
        return total

    return count(initial), visits


def verify():
    planes = {wedge(a, b) for a in range(64) for b in range(a) if pairing(a, b)}
    assert len(planes) == 336
    extensions = {p: [(q, STANDARD ^ p ^ q) for q in sorted(planes)
                      if STANDARD ^ p ^ q in planes] for p in planes}
    assert all(len(pairs) == 20 for pairs in extensions.values())
    cuts = [sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in PETERSEN)
            for mask in range(1 << 10) if bin(mask).count('1') % 2]
    assert len(cuts) == 512 and min(cuts) == 3
    # K_3,3 admits a classical three-edge coloring. Exercise the success branch.
    control = [(a, b) for a in range(3) for b in range(3, 6)]
    assert form_assignments(control, planes, extensions, first_only=True)[0] == 1
    completions, visits = form_assignments(PETERSEN, planes, extensions)
    assert completions == 0
    print('Petersen: 512 odd subsets, minimum crossing capacity 3; 336 planes, 20 partners each')
    print('root-fixed search: no completion;', visits[2], 'two-hole and', visits[1],
          'one-hole nodes; positive K3,3 control passed')
    # Explicit routing with two more qubits on the first spoke.
    layers = [[1, 3, 6, 7, 10], [0, 2, 4, 5, 8, 9, 10], list(range(10, 15))]
    for layer in layers:
        assert all(sum(v in PETERSEN[e] for e in layer) % 2 for v in range(10))
    loads = [sum(e in layer for layer in layers) for e in range(15)]
    assert loads == [3 if e == 10 else 1 for e in range(15)]
    print('attained with two added qubits on spoke (0,5)')


if __name__ == '__main__':
    verify()
