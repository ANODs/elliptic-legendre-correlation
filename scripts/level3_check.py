"""
Level 3: cubic signs of the 3-division polynomial
(pure Python; `python3 scripts/level3_check.py`, about a minute).

E : y^2 = f(x) = x^3 + a2 x^2 + a4 x + a6 over F_p with p = 1 mod 3, chi_3 a cubic character,
psi_3(x) = 3x^4 + 4 a2 x^3 + 6 a4 x^2 + 12 a6 x + 4 a2 a6 - a4^2   (its roots are the x-coordinates
of the points of order 3). The level-3 analogue of the sign eps(P) = chi(y(P)) is

    s(P) = chi_3(psi_3(x(P))),   s(O) = 0,        A3(T) = sum_U s(U) * conj(s(U + T)).

Part 1 checks, for curves WITHOUT rational 3-torsion and T = (t, yT) with yT != 0:

  (1) pointwise:  s(U) conj(s(U+T)) = chi_3(L_T(3U + 2T)),
      L_T(x, y) = 2 yT (y + yT) + f'(t) (x - t)   (the tangent line at -T), value chi_3(2 yT) at O;
  (2) A3(T) = sum_P chi_3(L_T(P));
  (3) A3(T) = -a(E'_T) = #E'_T(F_p) - p - 1 for the plane cubic
      E'_T : v^3 - 3 M(u) v = M(u) (u^2 - a2 - 3t),   M(u) = 2 yT u + f'(t).
      Points are counted by brute force, with a control curve (3t replaced by 2t) that must fail.

Part 2 computes the whole spectrum S(psi) = sum_P s(P) psi(P) for arbitrary curves and checks:
a shift by a rational point T of order 3 multiplies s by a constant cube root of unity c_T, hence
S(psi) = 0 unless c_T psi(T) = 1; this forces 0, 2/3, 8/9 of the lines to vanish when E(F_p) has
1, 3, 9 points of order dividing 3, and on the other lines |S|^2 <= 9q, 27q, 81q
(the Weil bound alone gives 81q).
"""
import cmath
import math
import random
import sys

from ecsign import Curve, is_prime, group_basis, dft2


def cubic_index(p):
    z = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    idx = {1: 0, z: 1, z * z % p: 2}
    return lambda a: None if a % p == 0 else idx[pow(a % p, (p - 1) // 3, p)]


def psi3(E, x):
    p = E.p
    return (3 * x ** 4 + 4 * E.a2 * x ** 3 + 6 * E.a4 * x * x + 12 * E.a6 * x
            + 4 * E.a2 * E.a6 - E.a4 ** 2) % p


def random_curve3(p, rng):
    while True:
        E = Curve(p, rng.randrange(p), rng.randrange(p), rng.randrange(p))
        if not E.singular():
            return E


def count_cubic(E, t, yT, e3, c=3):
    """Projective points of v^3 - 3 M v = M (u^2 - a2 - c t), M = 2 yT u + f'(t)."""
    p, fp, n = E.p, E.fder(t), 0
    for u in range(p):
        M = (2 * yT * u + fp) % p
        D = M * (u * u - E.a2 - c * t) % p
        n += sum(1 for v in range(p) if (v * v * v - 3 * M * v - D) % p == 0)
    return n + (3 if e3(2 * yT) == 0 else 0)      # at infinity: v^3 = 2 yT u^3


def part1(rng):
    print("Part 1: autocorrelation of s = chi_3(psi_3) on curves without rational 3-torsion")
    ok, total, control_hits, vals = True, 0, 0, []
    primes = [p for p in range(100, 420) if is_prime(p) and p % 3 == 1]
    for _ in range(12):
        p = rng.choice(primes)
        e3 = cubic_index(p)
        while True:
            E = random_curve3(p, rng)
            pts = E.points()
            if all(psi3(E, P[0]) != 0 for P in pts[1:]):
                break
        s = {P: e3(psi3(E, P[0])) for P in pts[1:]}
        good = [0, 0, 0]
        for T in rng.sample([P for P in pts[1:] if P[1] != 0], 12):   # the statement needs yT != 0
            t, yT = T
            fp = E.fder(t)
            L = lambda P: (2 * yT * (P[1] + yT) + fp * (P[0] - t)) % p
            twoT = E.add(T, T)
            cnt, pointwise = [0, 0, 0], True
            for U in pts[1:]:
                V = E.add(U, T)
                if V is None:
                    continue
                k = (s[U] - s[V]) % 3
                cnt[k] += 1
                P = E.add(E.mul(3, U), twoT)
                pointwise &= (k == (e3(2 * yT) if P is None else e3(L(P))))
            A = cnt[0] - cnt[1]
            real = cnt[1] == cnt[2]
            c2 = [0, 0, 0]
            c2[e3(2 * yT)] += 1
            for P in pts[1:]:
                k = e3(L(P))
                if k is not None:
                    c2[k] += 1
            sum_ok = c2[1] == c2[2] and c2[0] - c2[1] == A
            trace_ok = A == count_cubic(E, t, yT, e3) - p - 1
            control_hits += A == count_cubic(E, t, yT, e3, c=2) - p - 1
            good[0] += pointwise and real
            good[1] += sum_ok
            good[2] += trace_ok
            total += 1
            vals.append(A / math.sqrt(p))
        fine = good == [12, 12, 12]
        ok &= fine
        print(f"  p = {p}, y^2 = x^3 + {E.a2}x^2 + {E.a4}x + {E.a6}, #E = {len(pts)}: "
              f"pointwise {good[0]}/12, sum over the tangent line {good[1]}/12, "
              f"trace of E'_T {good[2]}/12  {'OK' if fine else 'FAIL'}")
    m2 = sum(v * v for v in vals) / len(vals)
    m4 = sum(v ** 4 for v in vals) / len(vals)
    print(f"  {total} shifts in all: max |A3|/sqrt(q) = {max(abs(v) for v in vals):.3f} (Hasse: 2), "
          f"E[A3^2]/q = {m2:.2f}, E[A3^4]/q^2 = {m4:.2f} (Sato-Tate: 1, 2); "
          f"control curve agrees on {control_hits}/{total} shifts")
    return ok and control_hits < total // 4


def part2(rng):
    print("Part 2: spectrum of s = chi_3(psi_3), all curves")
    w = cmath.exp(2j * math.pi / 3)
    phase = [1, w, w * w]
    bound = {1: 9, 3: 27, 9: 81}
    zero = {1: "0", 3: "2/3", 9: "8/9"}
    stat = {k: dict(n=0, mx=0.0, fmx=0.0, frac=set(), shift=True) for k in bound}
    primes = [p for p in range(300, 1300) if is_prime(p) and p % 3 == 1]
    for _ in range(240):
        p = rng.choice(primes)
        e3 = cubic_index(p)
        E = random_curve3(p, rng)
        pts = E.points()
        tors = [P for P in pts[1:] if psi3(E, P[0]) == 0]
        n1, n2, G1, G2 = group_basis(E, pts, rng)
        rows, coord, R = [], {}, None
        for a in range(n1):
            row, Q = [], R
            for b in range(n2):
                k = None if Q is None else e3(psi3(E, Q[0]))
                row.append(0 if k is None else phase[k])
                coord[Q] = (a, b)
                Q = E.add(Q, G2)
            rows.append(row)
            if G1 is not None:
                R = E.add(R, G1)
        d = stat[1 + len(tors)]
        # a shift by a point T of order 3 multiplies s by a constant cube root of unity c_T
        rule = []
        for T in tors:
            ks = set()
            for P in pts[1:]:
                Q = E.add(P, T)
                if Q is not None and P not in tors and Q not in tors:
                    ks.add((e3(psi3(E, Q[0])) - e3(psi3(E, P[0]))) % 3)
            d["shift"] &= len(ks) == 1
            rule.append((coord[T], ks.pop()))
        # S(psi) = c_T psi(T) S(psi), so S(psi) = 0 unless c_T psi(T) = 1
        P = [[abs(z) ** 2 / p for z in row] for row in dft2(rows)]
        forbidden = 0
        for j in range(n1):
            for k in range(n2):
                allowed = all((c - 3 * (j * a * n2 + k * b * n1) // (n1 * n2)) % 3 == 0
                              for (a, b), c in rule)
                if allowed:
                    d["mx"] = max(d["mx"], P[j][k])
                else:
                    forbidden += 1
                    d["fmx"] = max(d["fmx"], P[j][k])
        d["n"] += 1
        d["frac"].add(f"{forbidden * 9 // (n1 * n2)}/9" if forbidden * 9 % (n1 * n2) == 0 else "?")
    ok = True
    want = {1: {"0/9"}, 3: {"6/9"}, 9: {"8/9"}}
    for k in (1, 3, 9):
        d = stat[k]
        if d["n"] == 0:
            continue
        fine = d["mx"] <= bound[k] + 1e-6 and d["fmx"] < 1e-6 and d["frac"] == want[k] and d["shift"]
        ok &= fine
        print(f"  #E[3](F_p) = {k}: {d['n']} curves, max |S|^2/q = {d['mx']:.3f} (claim <= {bound[k]}), "
              f"forbidden lines: fraction {sorted(d['frac'])} (claim {zero[k]}), "
              f"max |S|^2/q on them {d['fmx']:.1e}, shift rule holds: {d['shift']}  "
              f"{'OK' if fine else 'FAIL'}")
    return ok


def main():
    rng = random.Random(33)
    ok1 = part1(rng)
    ok2 = part2(rng)
    print("ALL OK" if ok1 and ok2 else "SOMETHING FAILED")
    return 0 if ok1 and ok2 else 1


if __name__ == "__main__":
    sys.exit(main())
