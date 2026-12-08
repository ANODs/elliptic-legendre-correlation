"""
Power spectrum of the sign function eps(P) = chi(y(P)) on E(F_p)
(pure Python; `python3 scripts/spectrum_check.py`, about a minute; pass `big` for p ~ 2*10^5).

For a character psi of the finite group E(F_p) put

    S(psi) = sum_P eps(P) psi(P),        |S(psi)|^2 = sum_T psi(T) A(T)   (Wiener-Khinchin).

Claim checked here (see README, "Spectrum"): with R = number of roots of f in F_p,

    R = 0 :  |S(psi)|^2 <= 4 q   for every psi,
    R = 1 :  |S(psi)|^2 <= 8 q,  and S(psi) = 0 unless psi(T_e) = chi(-f'(e)),
    R = 3 :  |S(psi)|^2 <= 16 q, and S(psi) = 0 unless psi(T_e) = chi(-f'(e)) for all three e,

where T_e = (e, 0). The Weil bound alone gives 16 q in all three cases. The script computes the
whole spectrum (all N characters) with an FFT over the group Z/n1 x Z/n2 and reports
max |S|^2 / q, the fraction of vanishing lines, and the moments of |S|^2 / q over the lines
that are allowed to be nonzero (prediction: c * (Sato-Tate)^2, moments c, 2c^2, 5c^3, 14c^4
with c = 1, 2, 4).
"""
import random
import sys

from ecsign import chi, is_prime, group_basis, sign_array, dft2, random_curve

EPS = 1e-6


def spectrum(E, rng):
    pts = E.points()
    n1, n2, G1, G2 = group_basis(E, pts, rng)
    rows, coord = sign_array(E, n1, n2, G1, G2)
    sp = dft2(rows)
    return n1, n2, coord, [[abs(z) ** 2 / E.p for z in row] for row in sp]


def analyse(E, rng):
    p = E.p
    n1, n2, coord, P = spectrum(E, rng)
    roots = E.roots()
    # selection rule: psi_{j,k}(T_e) must equal c_e = chi(-f'(e))
    rule = []
    for e in roots:
        a, b = coord[(e, 0)]
        rule.append((a, b, chi(-E.fder(e), p)))

    def allowed(j, k):
        for a, b, c in rule:
            # psi_{j,k}(T_e) = exp(2 pi i (j a / n1 + k b / n2)) = +-1
            sign = 1 if (2 * j * a // n1 + 2 * k * b // n2) % 2 == 0 else -1
            if sign != c:
                return False
        return True

    vals, forbidden_max, n_forbidden = [], 0.0, 0
    for j in range(n1):
        for k in range(n2):
            if allowed(j, k):
                vals.append(P[j][k])
            else:
                n_forbidden += 1
                forbidden_max = max(forbidden_max, P[j][k])
    n = len(vals)
    mom = [sum(v ** r for v in vals) / n for r in (1, 2, 3)]
    return dict(p=p, R=len(roots), n1=n1, n2=n2, max=max(vals), mom=mom,
                frac_forbidden=n_forbidden / (n1 * n2), forbidden_max=forbidden_max)


def main():
    big = len(sys.argv) > 1 and sys.argv[1] == "big"
    rng = random.Random(2026)
    bound = {0: 4, 1: 8, 3: 16}
    plan = [(range(200, 1200), 120), (range(9000, 12000), 12)]
    if big:
        plan.append((range(200000, 203000), 3))
    ok = True
    for rng_p, count in plan:
        primes = [p for p in rng_p if is_prime(p)]
        for R in (0, 1, 3):
            worst, worst_forb, fracs, moms, noncyclic = 0.0, 0.0, set(), [0, 0, 0], 0
            for _ in range(count):
                E = random_curve(rng.choice(primes), rng, roots=R)
                d = analyse(E, rng)
                worst = max(worst, d["max"])
                worst_forb = max(worst_forb, d["forbidden_max"])
                fracs.add(round(d["frac_forbidden"], 6))
                noncyclic += d["n1"] > 1
                for i in range(3):
                    moms[i] += d["mom"][i] / count
            c = bound[R] // 4
            good = worst <= bound[R] + EPS and worst_forb < EPS
            ok &= good
            print(f"p in [{rng_p[0]}, {rng_p[-1]}], R = {R}, {count} curves ({noncyclic} non-cyclic): "
                  f"max |S|^2/q = {worst:.4f} (claim <= {bound[R]}), "
                  f"forbidden lines: fraction {sorted(fracs)}, max |S|^2/q = {worst_forb:.1e}; "
                  f"moments of allowed lines {[round(m, 3) for m in moms]} "
                  f"(prediction {[c, 2 * c * c, 5 * c ** 3]})  {'OK' if good else 'FAIL'}")
    print("ALL OK" if ok else "SOMETHING FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
