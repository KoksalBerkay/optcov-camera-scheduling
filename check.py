"""Independent exact checker for the OptCOV counterexample and ratio family."""

from collections import defaultdict
from functools import lru_cache
from fractions import Fraction


WEIGHTS = (1, 1, 3, 2)
CAMERAS = ({0, 1}, {0, 2}, {3})


def dec(state, i):
    return tuple(x - (i == j) for j, x in enumerate(state))


def box_lifetime(capacity):
    # Active prefix counts indexed by cumulative requests to each box.
    active = {(0,) * len(capacity): 1}
    weighted_counts = []
    while active:
        weighted_counts.append(sum(active.values()))
        nxt = defaultdict(int)
        for state, multiplicity in active.items():
            for i, wi in enumerate(WEIGHTS):
                if state[i] + 1 < capacity[i]:
                    target = tuple(x + (i == j) for j, x in enumerate(state))
                    nxt[target] += wi * multiplicity
        active = nxt
    return weighted_counts, sum(Fraction(c, 7**t) for t, c in enumerate(weighted_counts))


def energy(charges):
    return tuple(sum(charges[j] for j, coverage in enumerate(CAMERAS) if i in coverage)
                 for i in range(len(WEIGHTS)))


@lru_cache(None)
def lifetime(charges):
    if min(energy(charges)) <= 0:
        return Fraction(0)
    return 1 + sum(
        Fraction(w, 7) * max(lifetime(dec(charges, j)) for j, cover in enumerate(CAMERAS)
                             if i in cover and charges[j] > 0)
        for i, w in enumerate(WEIGHTS)
    )


@lru_cache(None)
def greedy(state):
    if min(energy(state)) <= 0:
        return Fraction(0)
    old = tuple(Fraction(c, w) for c, w in zip(energy(state), WEIGHTS))
    hot = {i for i, x in enumerate(old) if x == min(old)}
    value = Fraction(1)
    for i, wi in enumerate(WEIGHTS):
        live = [j for j, cov in enumerate(CAMERAS) if i in cov and state[j] > 0]
        fallback = not any(hot & CAMERAS[j] for j in live)

        def score(j):
            b = energy(dec(state, j))
            indices = CAMERAS[j] if fallback else range(4)
            return min(Fraction(b[k], WEIGHTS[k]) for k in indices)

        j = max(live, key=score)
        value += Fraction(wi, 7) * greedy(dec(state, j))
    return value


def finite_case():
    initial = (2, 3, 1)
    assert energy(initial) == (5, 2, 3, 1)
    post = [dec(initial, i) for i in (0, 1)]
    boxes = list(map(energy, post))
    assert boxes == [(4, 1, 3, 1), (4, 2, 2, 1)]
    global_score = [min(Fraction(7 * c, w) for c, w in zip(b, WEIGHTS)) for b in boxes]
    assert global_score == [Fraction(7, 2)] * 2
    score = [min(Fraction(7 * b[i], WEIGHTS[i]) for i in CAMERAS[j])
             for j, b in enumerate(boxes)]
    assert score == [7, Fraction(14, 3)]
    tails_a, box_a = box_lifetime(boxes[0])
    tails_b, box_b = box_lifetime(boxes[1])
    assert tails_a == [1, 4, 16, 37, 66, 90]
    assert tails_b == [1, 5, 15, 31, 52, 60]
    assert box_a == Fraction(239848, 117649) < Fraction(251300, 117649) == box_b
    assert lifetime(post[0]) == Fraction(93, 49) < lifetime(post[1]) == 2
    assert greedy(initial) == Fraction(823, 343) < Fraction(828, 343) == lifetime(initial)
    print("Three-camera instance: exact box scores and operational Bellman values verified.")


def ratio_family():
    for k in range(3, 129):
        for H in (k, 2*k, k*k):
            s = k*k
            M = 2*s+k
            demand = Fraction(H*(M+1), M)
            D_c = demand
            D_a = 2*H-D_c
            S_a = demand-D_a
            S_b = demand-Fraction(H,k)
            assert all(x>0 for x in (D_c,D_a,S_a,S_b))
            assert s*S_a+k*S_b == k*H
            assert 2*H*s+k*H+H == H*(M+1)
            upper = Fraction((k-2)*H*M,s) + Fraction(3*H*M,k)
            assert upper/(H*M) < Fraction(4,k)
            assert (2*H) % (H//k) == (k*H) % (H//k) == 0
    print("Worst-case family: 378 exact checks of fluid allocation, equal-battery copying and ratio arithmetic.")


if __name__ == "__main__":
    finite_case()
    ratio_family()
