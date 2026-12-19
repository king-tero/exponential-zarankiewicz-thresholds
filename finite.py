"""Integer checks of the explicit sided and ordinary thresholds."""
from functools import lru_cache
from math import comb, isqrt, factorial, prod


def check(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def cut_counts(s, t):
    return isqrt((6*t-1)//s)+1, isqrt(isqrt(24*t-1))+1


def parameters(s, d):
    # d=1 denotes the balanced sided case.
    t = (2 if d == 1 else 8*d-4)*s*s
    u, v = cut_counts(s, t)
    w = (1 if d == 1 else 2)*u + v
    p, r = (0, 0) if d == 1 else ((s+15)//16, (s+3)//4)
    b = (s if d == 1 else 2*s+p)+w
    return t, u, v, w, p, r, b


def degrees(t, v):
    high = t
    for i in range(1, v+1):
        a = 3
        while high-a > 1:
            j = (a+high)//2
            if comb(i+j, i) >= t:
                high = j
            else:
                a = j
        check(comb(i+high, i) >= t and
              (high == 4 or comb(i+high-1, i) < t), "degree", t, i, high)
        yield high
    check(high == 4, "terminal", t, v)


@lru_cache(None)
def width(s, d):
    t, u, v, w, p, r, b = parameters(s, d)
    if d != 1 and (s < 32 or w > 4*s):
        result = (4*d*s*s)**s
    else:
        total = prod(degrees(t, v))*4**(w-v)
        check(total <= 2**(2*w+3*v)*t*t, "degree product", s, d)
        numerator = 2**b*3**r*5**p*total
        denominator = 2**r*6**p
        result = numerator//denominator
        check(result*denominator == numerator, "integer width", s, d)
    if d == 1:
        check(result <= 2**(s+isqrt(40**2*s)), "sided threshold", s)
    if d == 2:
        check(4**s <= result and result**16 <= 2**(28*s+isqrt((16*84)**2*s))*135**s,
              "ordinary threshold", s)
    return result


def compare(d, power, expected):
    top = 4900 if d == 1 else 8100
    base = 2*d
    def rhs(s):
        return power**s if power else factorial(s-1)

    # On each branch both width(s,d)/base**s and rhs(s)/base**s
    # are nondecreasing. Isolate the small exceptions for the factorial.
    def visit(l, r):
        if width(l, d)*base**(r-l) >= rhs(r):
            return []
        if width(r, d) < rhs(l)*base**(r-l):
            return [(l, r)]
        check(l < r, "no decision", l, d)
        m = (l+r)//2
        return visit(l, m) + visit(m+1, r)

    ranges = []
    for a, c in ([(2, top)] if d == 1 else [(2, 2), (3, 3), (4, 31), (32, top)]):
        for l, r in visit(a, c):
            if ranges and ranges[-1][1] == l-1:
                ranges[-1] = (ranges[-1][0], r)
            else:
                ranges.append((l, r))
    check(factorial(top-1) > (3**d)**top and ranges == expected,
          "crossovers", d, power, ranges)
    target = f"{power}^s" if power else "(s-1)!"
    print(f"{'Sided' if d == 1 else 'Ordinary'} with L < {target} "
          f"for 2 <= s <= {top} precisely on {ranges}, also for all larger s")

def displayed_crossovers():
    # Bound the irrational power of two between consecutive integer powers
    # after raising the comparison to the 64th power. Lambda^16 = 135*2^28.
    for s0, c, target in ((4676, 40, 3), (7383, 84, 9)):
        for s in (s0-1, s0):
            p = 64*s
            base = 2**p if target == 3 else (135 * 2**28)**(p//16)
            root = isqrt((64*c)**2*s)
            if s < s0:
                check((base << root) >= target**p, "before crossover", s)
            else:
                check((base << (root+1)) < target**p, "after crossover", s)
    print("Displayed bounds PASS from s = 4676 (sided) and s = 7383 (ordinary)")


def small_thresholds(limit):
    ordinary = sided = partite = 0
    for s in range(2, limit+1):
        width(s, 1)
        result = width(s, 2)
        if s < 32:
            check(result == (8*s*s)**s, "fallback width", s)
        else:
            ordinary += 1
            check(((8*s*s)**s < result) == (s <= 38), "overlap", s)
            t, _, _, w, _, _, _ = parameters(s, 2)
            for k in range(1, s+1):
                _, _, _, _, p, r, _ = parameters(k, 2)
                B = 2*s+p-r
                check(p <= r and B-p >= s and 2*(B+r)**2 <= t
                      and 4*(r+w) >= k and 16*p >= k and 2*B >= 3*k+6*p,
                      "partite sizes", s, k)
                partite += 1
        for num, den in ((3, 2), (7, 3), (16, 1)):
            t = (2*num*s*s+den-1)//den
            u, v = cut_counts(s, t)
            result = 2**(s+u+v)*4**u*prod(degrees(t, v))
            check(result <= 2**(s+isqrt(40**2*num*s//den)),
                  "sided threshold", s, num, den)
            sided += 1
    print(f"Width bounds PASS for 2 <= s <= {limit}, "
          f"{ordinary} ordinary main, {limit-1-ordinary} ordinary fallback, "
          f"{limit-1+sided} sided")
    print(f"Partite parameter bounds PASS on {partite:,} choices")


def checks():
    cases = active = inactive = 0
    for d in (1, 2, 3, 7, 19, 100, 10000):
        for s in range(2, 10001):
            t, u, v, w, p, r, b = parameters(s, d)
            check((u-1)**2*s < 6*t <= u*u*s and (v-1)**4 < 24*t <= v**4,
                  "roots", s, d)
            if d == 1:
                check(t == 2*s*s and p == r == 0 and w == u+v and b == s+w,
                      "sided parameters", s)
            else:
                check(t == (8*d-4)*s*s and 16*(p-1) < s <= 16*p
                      and 4*(r-1) < s <= 4*r and w == 2*u+v and b == 2*s+p+w,
                      "ordinary parameters", s, d)
            m = b-w
            B = m-r
            check(p <= r and B-p >= s and (s < 32 or 2*m*m <= t), "sizes", s, d)
            if d == 1:
                check(s*u*(u+1) >= 6*t, "cone", s)
            elif s >= 32 and w <= 4*s:
                active += 1
                check(w*w >= 21**2*s and 2*B >= 3*s+6*p and b <= 7*s and
                      b-s-p-w == s, "clean", s, d)
                check(1+b.bit_length()+2*b+5*w+2*t.bit_length() <= 40*s and
                      b*(d-1)*s+s+(d-1)*s*s + 40*s - t <= -s*s-2, "union", s, d)
            else:
                inactive += 1
                check(d != 2 or s < 32, "ordinary fallback", s)
                # Bound S T^S by powers of two before the union bound.
                T = 4*d*s*s
                check(s.bit_length()+s*T.bit_length()+2*(d-1)*s*s+s-T-1 <= -s*s-2,
                      "fallback union", s, d)
            cases += 1
    print(f"Parameter identities and inequalities PASS on {cases:,} choices")
    print(f"Branch checks PASS on {active:,} active, {inactive:,} fallback, "
          f"{cases-active-inactive:,} sided choices")
    small_thresholds(128)
    for l in range(1, 100001):
        p = isqrt(l+1)+1
        q = max(5, 2*l+1)
        check((p-1)**2 < l+2 <= p*p and 4*(p+1) < q*q and p*p <= 4*l
              and (2*p-1)**2 <= 16*l, "compression", l)
        if l >= 100:
            check(100*p*p <= 11**2*l and 210*(l-2) >= 201*l, "flag", l)
        elif l >= 4:
            check((5*(l*l+3*l))**2 <= 52**2*l**3 and 210*(l-2) >= 105*l, "short flag", l)
    print("Compression rounding and error absorption PASS up to 100,000")
    displayed_crossovers()
    check(2**110 < 3**70, "sided base")
    check(135**90*2**(28*90+16*84) < 9**(16*90), "ordinary base")
    print("Base comparisons PASS at sqrt(s) >= 70 and >= 90 respectively")
    compare(1, 0, [(51, 4900)])
    compare(1, 3, [(1318, 4900)])
    compare(2, 0, [(252, 8100)])
    compare(2, 9, [(4649, 4656), (4659, 8100)])


if __name__ == "__main__":
    checks()
