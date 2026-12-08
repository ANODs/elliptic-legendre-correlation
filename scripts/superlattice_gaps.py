"""
Minigaps of a 1D superlattice whose on-site potential follows the elliptic sign sequence
(pure Python; `python3 scripts/superlattice_gaps.py [p]`, about 15 s for the default p = 997).

Tight-binding chain, period N:   psi_{n+1} + psi_{n-1} + W s_n psi_n = E psi_n,   s_{n+N} = s_n.
For W = 0 the band E = 2 cos(mu) is folded N times; a weak potential opens a minigap at every
mu_k = pi k / N, k = 1..N-1, and first-order (two-wave) theory gives

    width_k = 2 W |s^(k)| / N,        s^(k) = sum_n s_n exp(-2 pi i k n / N).

So the minigap widths ARE the Fourier amplitudes of the sequence. The same |s^(k)|^2 is the
structure factor seen in diffraction and, for a weak random-like potential, the quantity that
sets the inverse localization length (Izrailev-Krokhin).

The script measures the true gap widths from the transfer matrix (edges are the roots of
trace = +-2, found by bisection; no perturbation theory) for three sequences of about the same
length: s_n = chi(y(nG)) on a curve with odd #E, the Legendre sequence s_n = chi(n), and random
signs. It prints how well the first-order formula holds and the statistics of the normalized
widths g_k = width_k sqrt(N) / (2W), for which the spectrum results predict
    elliptic: g_k <= 2 sqrt(q/N), g^2 ~ Sato-Tate^2 (moments 1, 2, 5);   Legendre: g_k = 1;
    random:   g^2 exponential (moments 1, 2, 6), no upper bound (max g^2 ~ ln N).
"""
import math
import random
import sys

from ecsign import chi, is_prime, group_basis, sign_array, dft, random_curve

W = 0.0001


def trace(v, E):
    a, b, c, d = 1.0, 0.0, 0.0, 1.0
    for vn in v:
        t = E - vn
        a, b, c, d = a * t + b, -a, c * t + d, -c
    return a + d


def gap_widths(s):
    N = len(s)
    v = [W * x for x in s]
    widths = []
    gr = (math.sqrt(5) - 1) / 2
    for k in range(1, N):
        mu = math.pi * k / N
        Ek, h = 2 * math.cos(mu), math.pi / N * math.sin(mu)
        sgn = 1 if k % 2 == 0 else -1
        g = lambda E: sgn * trace(v, E) - 2.0   # > 0 inside the gap
        lo, hi = Ek - h, Ek + h
        # golden-section search for the maximum of g
        a, b = lo, hi
        x1, x2 = b - gr * (b - a), a + gr * (b - a)
        f1, f2 = g(x1), g(x2)
        for _ in range(24):
            if f1 < f2:
                a, x1, f1 = x1, x2, f2
                x2 = a + gr * (b - a)
                f2 = g(x2)
            else:
                b, x2, f2 = x2, x1, f1
                x1 = b - gr * (b - a)
                f1 = g(x1)
        xm, fm = (x1, f1) if f1 > f2 else (x2, f2)
        if fm <= 0:
            widths.append(0.0)
            continue
        edges = []
        for out in (lo, hi):
            inn = xm
            for _ in range(26):
                mid = (inn + out) / 2
                if g(mid) > 0:
                    inn = mid
                else:
                    out = mid
            edges.append((inn + out) / 2)
        widths.append(abs(edges[1] - edges[0]))
    return widths


def report(name, s, q=None):
    N = len(s)
    amp = [abs(z) for z in dft(s)]
    meas = gap_widths(s)
    # gaps near the band edges are not perturbative (sin(mu) -> 0): keep 0.1 N <= k <= 0.9 N
    bulk = [k for k in range(1, N) if 0.1 * N <= k <= 0.9 * N]
    pred = {k: 2 * W * amp[k] / N for k in bulk}
    mean = sum(pred.values()) / len(bulk)
    err = max(abs(meas[k - 1] - pred[k]) for k in bulk) / mean
    g2 = [(meas[k - 1] * math.sqrt(N) / (2 * W)) ** 2 for k in bulk]
    mom = [sum(x ** r for x in g2) / len(g2) for r in (1, 2, 3)]
    cap = f" (cap 4q/N = {4 * q / N:.3f})" if q else ""
    print(f"{name:9s} N = {N}, {len(bulk)} bulk gaps: first-order formula off by at most "
          f"{100 * err:.2f}% of the mean width; g^2: max {max(g2):.3f}{cap}, min {min(g2):.4f}, "
          f"moments {[round(m, 2) for m in mom]}")
    return g2


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 997
    assert is_prime(p)
    rng = random.Random(3)
    while True:
        E = random_curve(p, rng, roots=0)
        pts = E.points()
        n1, n2, G1, G2 = group_basis(E, pts, rng)
        if n1 == 1:
            break
    rows, _ = sign_array(E, n1, n2, G1, G2)
    N = n2
    print(f"curve y^2 = x^3 + {E.a4} x + {E.a6} over F_{p}, #E = {N} (cyclic, odd), W = {W}")
    report("elliptic", rows[0], q=p)
    pl = next(n for n in range(N, 2 * N) if is_prime(n))
    report("Legendre", [chi(n, pl) for n in range(pl)])
    for i in range(2):
        report(f"random {i + 1}", [rng.choice((-1, 1)) for _ in range(N)])


if __name__ == "__main__":
    main()
