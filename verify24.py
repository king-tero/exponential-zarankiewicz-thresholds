"""Integer and finite-model checks for the circuit and degree estimates."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from finite import parameters


def check(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def flag_saving(limit):
    # d2 = 2D_0, a2 = 2A, j8 = 8J. Include odd lengths.
    cases = 0
    for d2 in range(1, limit + 1):
        for k in range(1 + d2 // 2):
            a2 = d2 - 2*k
            for j in range(1 + k):
                for z in range(j, j + a2//2 + 1):
                    for h in range(1 + d2//2 - z):
                        j8 = 4*((k-j)*h + z*a2 - z*z + j*j)
                        # Recompute the saving by subtracting the number
                        # of choices of U and the isotropic extension.
                        before8 = 4*k*a2 + a2*a2
                        after8 = (8*j*(z-j) + 4*(k-j)*(a2-h)
                                  + (a2-2*z+2*j)**2)
                        check(j8 == before8 - after8,
                              "flag identity", d2, k, j, z, h)
                        check(d2*j8 >= 2*(h+z)*a2*min(a2, 2*k),
                              "flag saving", d2, k, j, z, h)
                        cases += 1
    print(f"Flag identity and saving PASS on {cases:,} parameter choices")


def circuit_algebra(limit):
    cases = 0
    for s in range(32, limit+1):
        _, _, _, w, p, r, b = parameters(s, 2)
        ell = r+w
        D = b-s
        check(ell == (s+3)//4 + D-s-p and ell >= 4, "L_0", s)
        for l in range(4, s+1):
            # Cost of slack in epsilon after maximizing the Delta term.
            check(2*(b-ell) >= 3*l+6*p, "rounding", s, l)
            for k in range(1, min(l//2, ell+1)+1):
                a2 = l-2*k
                phi8 = 2*a2*(l-2*ell) - a2*a2
                psi8 = a2*min(2*k, a2)
                check(phi8 <= psi8+4*a2 and 0 <= psi8 <= 4*p*l,
                      "phi or psi", s, l, k)
                for c in {k, l//2}:
                    eps2 = l-2*c
                    raw8 = (4*k*a2 + a2*a2 + 6*l*eps2
                            + 8*(ell*k+(b-ell)*c-D*(l-1)-s))
                    expanded8 = (-4*(D-s)*(l-2)+phi8
                                 -2*(2*(b-ell)-3*l)*eps2)
                    check(raw8 == expanded8, "tuple normalization", s, l, c, k)
                    cases += 1
    print(f"Circuit algebra PASS on {cases:,} choices")


def circuit_bounds(limit):
    # Test the actual parameters and the least admissible L_0 separately.
    cases = positive = excess = 0
    for l in range(4, limit+1):
        triples = sum(c*(l-c) for c in range(1, l//2+1))
        check(4*triples <= l**3, "dimension choices", l)
        s = max(32, l)
        _, _, _, w, p, r, b = parameters(s, 2)
        D = b-s
        for k in range(1, l//2+1):
            a2 = l-2*k
            psi8 = a2*min(2*k, a2)
            for ell in (r+w, max((l+3)//4, k-1)):
                phi8 = 2*a2*(l-2*ell) - a2*a2
                positive += phi8 > 0
                excess += phi8 > psi8
                check(phi8 <= min(2*a2*k, a2*a2+4*a2, psi8+4*a2)
                      and 0 <= 4*psi8 <= l*l <= 16*p*l, "tight bounds", l, k, ell)
                for c in sorted({k, l//2}):
                    eps2 = l-2*c
                    # Piecewise affine in Delta, with a break at 3 epsilon.
                    cut = 3*eps2//2
                    for delta in sorted({1, l-c, cut, cut+1}):
                        if not 1 <= delta <= l-c:
                            continue
                        theta_l = max(0, 2*delta-3*eps2)
                        check(0 <= theta_l <= l and
                              2*p*delta <= p*(theta_l+3*eps2), "Delta", l, c, delta)
                        # In units of 1/(8l), omit only the common flag error.
                        raw = l*(4*k*a2+a2*a2+6*l*eps2 + 8*(ell*k+(b-ell)*c
                                 - D*(l-1)-s+p*(delta-1)+l-1)) - theta_l*psi8
                        expanded = l*(-4*(D-s)*(l-2)+phi8+8*p*(delta-1)
                                      -2*(2*(b-ell)-3*l)*eps2+8*(l-1)) - theta_l*psi8
                        bound = l*(-4*w*(l-2)+4*a2+8*(l-1))
                        slack = 2*(b-ell)-3*l-6*p
                        check(slack >= 0 and raw == expanded and
                              raw <= bound-2*l*slack*eps2,
                              "circuit exponent", s, l, k, c, delta, ell)
                        cases += 1
        # Twice the flag error plus twice (l-1)+2A, using 2A <= l-2.
        if l < 100:
            check(l*l+4+2*(l-1)+l-2 == l*l+3*l and
                  25*(l*l+3*l)**2 <= 52**2*l**3, "short error", l)
            factor = 105
        else:
            check(25*(2*(l-1)+l-2)**2 <= 16*l**3, "long error", l)
            factor = 201
        check((10*w*(l-2))**2 >= (factor*l)**2*s, "absorption", s, l)
    check(positive and excess, "inactive phi tests")
    print(f"Circuit exponent PASS on {cases:,} choices, "
          f"{positive:,} positive phi and {excess:,} phi > psi cases")


def uniform_tail():
    # q >= 67 and sqrt(S)/20 >= sqrt(32)/20 > 13/46.
    y = Fraction(61, 200)
    check(32*46**2 > (20*13)**2 and 67**13*y**46 > 1
          and 32*100**2 > (5*113)**2, "tail ratio")
    # Fourth differences of (j+4)^3 give the numerator after multiplying
    # its generating series by (1-y)^4.
    coeff = [sum((-1)**i*comb(4, i)*(j+4-i)**3 for i in range(j+1))
             for j in range(4)]
    check(coeff == [64, -131, 100, -27] and
          sum(c*y**j for j, c in enumerate(coeff)) < 140*(1-y)**4, "tail sum")
    print("Uniform circuit tail PASS with constant 35 for S >= 32 and prime q > 2S")


def degree_and_spectrum(limit):
    cases = 0
    for s in range(2, limit+1):
        for j in (0, 1, s//16):
            # Ratio of the degree products before and after lifting.
            B, R, w, P = 2*s, s//4, 3, j
            M = B+R
            numerator = 10**P * 12**(M-P) * 6**w
            denominator = 6**B * 4**R * 3**w
            check(numerator*2**R*6**P == denominator*2**(M+w)*3**R*5**P,
                  "degree identity", s, j)
            cases += 1
        if s >= 8:
            # 3 eta (1-eta/(25s)) > s-1 for eta=(3s-4)/8.
            check(3*(3*s-4)*(200*s-(3*s-4)) > 1600*s*(s-1),
                  "Ramsey inequality", s)
    # 4*(135/16)^(1/16) bracketed without floating point.
    check(16*4570338**16 < 135*4000000**16 < 16*4570339**16, "base")
    print(f"Weighted degree identity PASS on {cases:,} choices")
    print(f"Ramsey inequality PASS for 8 <= s <= {limit}")
    print("Ordinary base lies in (4.570338, 4.570339)")


def patterns():
    # Separate small model of the symmetric colouring conclusion, from
    # the classical cubic norm. It is not the random asymptotic construction.
    # K=F5[T]/(T^3+T+1). Multiplication by a+bT+cT^2 has columns
    # (a,b,c), (-c,a-c,b), (-b,-b-c,a-c).
    q = 5
    field = range(q)
    check(all((x**3+x+1) % q for x in field), "cubic reducible")

    def norm(a, b, c):
        return (a*((a-c)**2 + b*(b+c)) + c*(b*(a-c) + c*(b+c))
                - b*(b*b - c*(a-c))) % q

    points = list(product(field, repeat=3))
    check(sum(norm(*x) == 0 for x in points) == 1, "anisotropy")
    # Translating all three arguments by -x and the candidate by +x
    # preserves all sums. Check even the candidates on the three centres.
    matrix = [[norm(a+d, b+e, c+f) for d, e, f in points]
              for a, b, c in points]
    stats = Counter()
    for i, j in combinations(range(1, len(points)), 2):
        counts = Counter(zip(matrix[0], matrix[i], matrix[j]))
        stats.update(counts.values())
        stats[0] += q**3-len(counts)
    check(max(stats) <= 6 and sum(stats.values()) == comb(q**3-1, 2)*q**3,
          "pattern failure", stats)
    print("Cubic norm control PASS over F5, multiplicity histogram", dict(sorted(stats.items())))


if __name__ == "__main__":
    flag_saving(64)
    circuit_algebra(180)
    circuit_bounds(180)
    uniform_tail()
    degree_and_spectrum(1000)
    patterns()
