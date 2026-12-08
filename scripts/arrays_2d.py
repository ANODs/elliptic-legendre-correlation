"""
Two-dimensional sign arrays and cross-correlations (pure Python; `python3 scripts/arrays_2d.py`,
about a minute).

Part 1. When E(F_p) = Z/n1 x Z/n2 is not cyclic, s[a][b] = eps(a G1 + b G2) is an n1 x n2 array
on a torus. The theorem holds for every shift T, so the periodic 2D autocorrelation is
A(T) = -chi(-1) a(E_{inf,x(T)}) exactly (odd #E), hence |A(T)| <= 2 sqrt(q) off the peak, and the
2D spectrum obeys |S|^2 <= 4q. Square arrays n x n arise from y^2 = x^3 + b over
p = n^2 +- n + 1 (curves with j = 0). The script builds such arrays, checks the autocorrelation
against the trace formula for EVERY shift by direct summation, and reports the peak-to-sidelobe
figures.

Part 2. Cross-correlation between different sequences of the same odd length N (cyclic groups):
  (a) decimations of one sequence, n -> eps(u n G), u = 2, 3, 5 (the same curve read with step u);
  (b) two non-isomorphic curves over F_p with the same #E, for every identification of the two
      groups G -> u G'.
No exact formula is claimed here; the numbers show what to expect: max |C| / sqrt(q).
"""
import math
import random
import sys

from ecsign import Curve, chi, is_prime, group_basis, sign_array, dft2, random_curve


def autocorr_2d(rows, a, b):
    n1, n2 = len(rows), len(rows[0])
    return sum(rows[i][j] * rows[(i + a) % n1][(j + b) % n2] for i in range(n1) for j in range(n2))


def part1(rng):
    print("Part 1: square arrays n x n from y^2 = x^3 + b over F_p, p = n^2 +- n + 1")
    ok = True
    for n in (9, 15, 21, 27):
        found = False
        for p in (n * n + n + 1, n * n - n + 1):
            if not is_prime(p) or found:
                continue
            for b in range(1, p):
                E = Curve(p, 0, 0, b)
                if E.roots():
                    continue
                pts = E.points()
                if len(pts) != n * n:
                    continue
                n1, n2, G1, G2 = group_basis(E, pts, rng)
                if n1 != n:
                    continue
                rows, coord = sign_array(E, n1, n2, G1, G2)
                inv = {v: k for k, v in coord.items()}
                worst, exact = 0, True
                for a in range(n1):
                    for c in range(n2):
                        if a == 0 and c == 0:
                            continue
                        A = autocorr_2d(rows, a, c)
                        t = inv[(a, c)][0]
                        exact &= (A == -chi(-1, p) * E.a_inf(t))
                        worst = max(worst, abs(A))
                peak = autocorr_2d(rows, 0, 0)
                spec = max(abs(z) ** 2 for row in dft2(rows) for z in row) / p
                good = exact and worst <= 2 * math.sqrt(p) and spec <= 4 + 1e-9
                ok &= good
                print(f"  n = {n}: p = {p}, b = {b}: array {n1} x {n2}, peak {peak}, "
                      f"max sidelobe {worst} (2 sqrt q = {2 * math.sqrt(p):.1f}), "
                      f"formula exact for all {n1 * n2 - 1} shifts: {exact}, "
                      f"max |S|^2/q = {spec:.3f}  {'OK' if good else 'FAIL'}")
                found = True
                break
        if not found:
            print(f"  n = {n}: no prime p = n^2 +- n + 1 with a suitable curve")
    # a generic (not j = 0) rectangular example
    primes = [p for p in range(300, 1500) if is_prime(p)]
    best = None
    for _ in range(4000):
        E = random_curve(rng.choice(primes), rng, roots=0)
        if E.a4 == 0:
            continue
        pts = E.points()
        n1, n2, G1, G2 = group_basis(E, pts, rng)
        if n1 >= 5 and (best is None or n1 > best[1]):
            best = (E, n1, n2, G1, G2)
    if best:
        E, n1, n2, G1, G2 = best
        rows, coord = sign_array(E, n1, n2, G1, G2)
        inv = {v: k for k, v in coord.items()}
        worst, exact = 0, True
        for a in range(n1):
            for c in range(n2):
                if a or c:
                    A = autocorr_2d(rows, a, c)
                    exact &= (A == -chi(-1, E.p) * E.a_inf(inv[(a, c)][0]))
                    worst = max(worst, abs(A))
        spec = max(abs(z) ** 2 for row in dft2(rows) for z in row) / E.p
        ok &= exact and spec <= 4 + 1e-9
        print(f"  generic: y^2 = x^3 + {E.a4} x + {E.a6} over F_{E.p}: array {n1} x {n2}, "
              f"max sidelobe {worst} (2 sqrt q = {2 * math.sqrt(E.p):.1f}), formula exact: {exact}, "
              f"max |S|^2/q = {spec:.3f}")
    return ok


def cyclic_sequence(E, rng):
    pts = E.points()
    n1, n2, G1, G2 = group_basis(E, pts, rng)
    if n1 != 1:
        return None
    rows, _ = sign_array(E, n1, n2, G1, G2)
    return rows[0]


def max_cross(a, b):
    N = len(a)
    bb = b + b
    return max(abs(sum(x * y for x, y in zip(a, bb[m:m + N]))) for m in range(N))


def part2(rng):
    print("Part 2: cross-correlation, max over all shifts of |C| / sqrt(q)")
    primes = [p for p in range(280, 420) if is_prime(p)]
    # (a) decimations
    for _ in range(3):
        p = rng.choice(primes)
        while True:
            E = random_curve(p, rng, roots=0)
            s = cyclic_sequence(E, rng)
            if s is not None:
                break
        N = len(s)
        out = []
        for u in (2, 3, 5, 7):
            if math.gcd(u, N) == 1:
                out.append(f"u = {u}: {max_cross(s, [s[u * n % N] for n in range(N)]) / math.sqrt(p):.2f}")
        print(f"  (a) p = {p}, N = {N}: " + ", ".join(out))
    # (b) two curves with the same order
    done = 0
    while done < 3:
        p = rng.choice(primes)
        seen = {}
        pair = None
        for _ in range(400):
            E = random_curve(p, rng, roots=0)
            s = cyclic_sequence(E, rng)
            if s is None:
                continue
            j = (4 * E.a4 ** 3 * pow(4 * E.a4 ** 3 + 27 * E.a6 ** 2, -1, p)) % p
            N = len(s)
            if N in seen and seen[N][0] != j:
                pair = (seen[N][1], s)
                break
            seen[N] = (j, s)
        if pair is None:
            continue
        s1, s2 = pair
        N = len(s1)
        vals = sorted(max_cross(s1, [s2[u * n % N] for n in range(N)]) / math.sqrt(p)
                      for u in range(1, N) if math.gcd(u, N) == 1)
        rnd = sorted(max_cross([rng.choice((-1, 1)) for _ in range(N)],
                               [rng.choice((-1, 1)) for _ in range(N)]) / math.sqrt(N)
                     for _ in range(40))
        print(f"  (b) p = {p}, N = {N}, {len(vals)} identifications: min {vals[0]:.2f}, "
              f"median {vals[len(vals) // 2]:.2f}, max {vals[-1]:.2f};  "
              f"two random sequences: median {rnd[20]:.2f}")
        done += 1


def main():
    rng = random.Random(5)
    ok = part1(rng)
    part2(rng)
    print("PART 1 ALL OK" if ok else "PART 1 FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
