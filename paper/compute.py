"""Hermetic exact computation for the restricted-greedy Egyptian fraction note.

Independent of the Lean development. It reruns the restricted greedy
algorithm with exact rational arithmetic, rederives the 22 trap classes of
the 1 mod 3 staircase from the orbits themselves, replays the witnesses,
the 1 mod 6 and 5 mod 7 orbits, the term-count residue law on a finite
census, and the comparison with the invariant of the earlier pull request.
"""

# Standard Library
from fractions import Fraction
from math import gcd, isqrt

from ouropen_emit import Emitter

# The unit-start search selects starts by numerator pattern alone. Its
# cross-check, the six-step return checks and the census all use in_trap,
# which tests Q mod 25 against this list.
S25 = (2, 4, 6, 7, 9, 14, 16, 17, 19, 21, 24)


def least_d(p, q, c, k):
    """Least d >= q/p in the progression c, c + k, c + 2k, ..."""
    m = max(-(-q // p), c)
    return m + (c - m) % k


def step(x, c, k):
    """One restricted greedy step: returns (d, x - 1/d)."""
    d = least_d(x.numerator, x.denominator, c, k)
    return d, x - Fraction(1, d)


def orbit(x, c, k, n):
    """Exact orbit: lists of denominators d and of states after each step."""
    ds, xs = [], []
    for _ in range(n):
        if x == 0:
            break
        d, x = step(x, c, k)
        ds.append(d)
        xs.append(x)
    return ds, xs


def unit_sum(ds):
    return sum((Fraction(1, d) for d in ds), Fraction(0))


def in_trap(Q):
    return (Q % 2 == 1 and Q % 3 == 2 and Q % 7 in (0, 5)
            and Q % 25 in S25)


def in_trap57(Q):
    return Q % 3 == 1 and Q % 49 == 11 and Q % 37 in (0, 36)


class Walk:
    """Greedy from p/q for c = 1, k = 3 with the denominator never formed.

    Each step records (p, r, j, g), where r = (-q) mod p and
    d = (q + r)/p + j. The unreduced numerator is N = r + p*j.
    For N > 0, g = gcd(N, q*d). Replaying these steps from q0 gives
    the reduced denominator modulo X.
    For N = 0, the last entry stores 1 in the g slot as a placeholder.
    classify stops at zero without replaying that entry. Replaying it
    would give q*d modulo X, even though zero reduces to 0/1.
    """

    def __init__(self, p, q):
        g = gcd(p, q)
        self.q0, self.p = q // g, p // g
        self.hist = []

    def qmod(self, X):
        mods = [X]
        for p, _, _, g in reversed(self.hist):
            mods.append(mods[-1] * p * g)
        mods.reverse()
        Q = self.q0 % mods[0]
        for (p, r, j, g), Xi in zip(self.hist, mods):
            Xp = Xi // p
            d = ((Q + r) // p + j) % Xp
            Q = (Q * d % Xp) // g
        return Q

    def step(self):
        p = self.p
        Q = self.qmod(3 * p)
        r = (-Q) % p
        j = (1 - (Q + r) // p) % 3
        N = r + p * j
        if N == 0:
            self.hist.append((p, r, j, 1))
            self.p = 0
            return 0
        Q = self.qmod(p * N)
        d = ((Q + r) // p + j) % N
        g = gcd(N, Q * d % N)
        self.hist.append((p, r, j, g))
        self.p = N // g
        return self.p

    def in_stair(self):
        return self.p == 1 and in_trap(self.qmod(1050))


def classify(p, q, cap):
    """('stop', k) after k terms, ('stair', k) on entry, or ('open', cap)."""
    w = Walk(p, q)
    for k in range(cap + 1):
        if w.p == 0:
            return 'stop', k
        if w.in_stair():
            return 'stair', k
        if k < cap:
            w.step()
    return 'open', cap


def numerators(p, q, steps):
    w = Walk(p, q)
    out = [w.p]
    for _ in range(steps):
        out.append(w.step() if w.p else 0)
    return out


def digits(n):
    """Number of decimal digits of n >= 1, exactly, without str()."""
    k = max(1, int(n.bit_length() * 0.30102999566))
    while 10**k <= n:
        k += 1
    while k > 1 and 10**(k - 1) > n:
        k -= 1
    return k


def commas(values):
    return ', '.join(str(v) for v in values)


def box1_witness_check() -> None:
    """Exact verbatim replay of Box 1 (Instant Witness Check)."""
    from fractions import Fraction as F
    def greedy(x, c, k, n):
        nums, q = [x.numerator], x.denominator
        for _ in range(n):
            m = max(-(-x.denominator//x.numerator), c)
            d = m + (c - m) % k
            x -= F(1, d)
            nums.append(x.numerator); q = x.denominator
        return nums, q
    assert sum(F(1, d) for d in [7, 34, 238]) == F(3, 17)
    assert sum(F(1, d) for d in [88, 616]) == F(1, 77)
    nums, q = greedy(F(3, 17), 1, 3, 4)
    assert nums == [3, 4, 5, 6, 1] and q % 1050 == 539
    n57, q57 = greedy(F(2, 31), 5, 7, 12)
    assert n57[-1] == 1 and q57 % 5439 == 5254


def main() -> None:
    e = Emitter()
    box1_witness_check()

    # 1. The lazy engine against exact fractions, every step of every start.
    qmax_lazy, steps_lazy = 60, 18
    n_lazy = 0
    for q in range(2, qmax_lazy + 1):
        for p in range(1, q):
            if gcd(p, q) != 1 or q % 3 == 0:
                continue
            w = Walk(p, q)
            x = Fraction(p, q)
            for _ in range(steps_lazy):
                if x == 0:
                    break
                _, x = step(x, 1, 3)
                n_lazy += 1
                got = w.step()
                if got != x.numerator:
                    raise AssertionError(f'lazy engine differs at {p}/{q}')
    e.check('lazy_vs_exact', n_lazy > 0)
    e.emit('lazy_steps_checked', n_lazy, note='steps compared')
    e.emit('lazy_qmax', qmax_lazy, note='input_param:lazy check bound')
    e.emit('lazy_depth', steps_lazy, note='input_param:lazy check depth')

    # 2. The trap classes rederived from orbits of the starts 1/n.
    nmax, depth = 2200, 44
    stair = [1, 2, 3, 4, 5, 6]
    never = []
    for n in range(2, nmax + 1):
        if n % 3 == 0:
            continue
        nums = numerators(1, n, depth)
        if nums == (stair * depth)[:depth + 1]:
            never.append(n)
        else:
            assert 0 in nums, f'1/{n} neither stops nor climbs'
    classes = sorted({n % 1050 for n in never})
    prime_power = [r for r in range(1050) if in_trap(r)]
    e.check('classes_match_prime_powers', classes == prime_power)
    e.emit('trap_classes', len(classes), note='classes mod trap modulus')
    e.emit('trap_modulus', 2 * 3 * 5 * 5 * 7, note='input_param:2*3*5^2*7')
    assert classes[0] == 77
    e.emit('never_starts', len(never), note='starts 1/n, n<=nmax, no stop')
    e.emit('never_nmax', nmax, note='input_param:start bound')
    e.emit('never_depth', depth, note='input_param:greedy steps compared')
    e.emit_table('trap_residues', commas(classes))
    assert [len({r % m for r in classes}) for m in (2, 3, 7, 25)] == [
        1, 1, 2, 11
    ]
    e.emit_table('trap_mod25_values',
                 commas(sorted({r % 25 for r in classes})))

    # 3. Six exact steps from 1/Q for Q in every trap class.
    starts = 0
    nblocks = 2
    for r in classes:
        for t in range(20):
            Q = r + 1050 * t
            ds, xs = orbit(Fraction(1, Q), 1, 3, 6 * nblocks)
            nums = [x.numerator for x in xs]
            assert nums == (stair[1:] + stair[:1]) * nblocks, (Q, nums)
            assert all(a < b for a, b in zip(ds, ds[1:])), Q
            for b in range(nblocks):
                x = xs[6 * b + 5]
                assert x.numerator == 1 and in_trap(x.denominator), (Q, b)
            starts += 1
    e.emit('six_step_starts', starts, note='exact starts 1/Q replayed')

    # 4. Witnesses and their finite sums, exact.
    def witness(x, c, k, ds, key):
        assert unit_sum(ds) == x, key
        assert len(set(ds)) == len(ds)
        assert all(d % k == c % k for d in ds), key

    witness(Fraction(3, 17), 1, 3, [7, 34, 238], 'w317')
    witness(Fraction(1, 77), 1, 3, [88, 616], 'w177')
    witness(Fraction(1, 119), 1, 3, [136, 952], 'w1119')
    witness(Fraction(1, 77), 1, 6, [85, 1285, 4369, 4675, 764575], 'w6')
    witness(Fraction(2, 31), 5, 7,
            [33, 40, 152, 572, 1475, 4842, 868775, 3902652], 'w57')

    # 5. Orbits from the witnesses: numerators, denominators, sizes.
    ds, xs = orbit(Fraction(3, 17), 1, 3, 12)
    nums = [x.numerator for x in xs]
    assert nums == [4, 5, 6, 1, 2, 3, 4, 5, 6, 1, 2, 3]
    assert all(a < b for a, b in zip(ds, ds[1:]))
    e.emit_table('nums_317', commas([3] + nums))
    assert ds[:2] == [7, 31]
    e.emit('d317_3', ds[2], note='third denominator for 3/17')
    e.emit('d317_4', ds[3], note='fourth denominator for 3/17')
    e.emit('q317_4', xs[3].denominator, note='unit denominator at step 4')
    assert xs[3].denominator % 1050 == 539
    e.emit('q317_3', xs[2].denominator, note='denominator after step 3')
    assert xs[2].denominator % 7 == 0
    e.emit('digits317_12', digits(orbit(Fraction(3, 17), 1, 3, 12)[1][11].denominator), note='digits of the denominator after 12 steps')

    ds, xs = orbit(Fraction(1, 77), 1, 3, 12)
    nums = [x.numerator for x in xs]
    assert nums == [2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 6, 1]
    assert all(a < b for a, b in zip(ds, ds[1:]))
    e.emit_table('nums_177', commas([1] + nums))
    e.emit('digits177_12', digits(xs[11].denominator),
           note='digits of the denominator after 12 steps')
    e.emit('d177_1', ds[0], note='first denominator chosen for 1/77')
    e.emit('d177_2', ds[1], note='second denominator for 1/77')
    e.emit('d177_3', ds[2], note='third denominator for 1/77')
    e.emit('sq177', 77 * ds[0] + 1, note='77*79+1')
    sq177_root = isqrt(77 * ds[0] + 1)
    assert 77 * ds[0] + 1 == sq177_root * sq177_root
    e.emit('sq177_root', sq177_root, note='exact square root of 77*79+1')

    ds, xs = orbit(Fraction(1, 119), 1, 3, 8)
    nums = [x.numerator for x in xs]
    assert nums == [2, 3, 4, 5, 6, 1, 2, 3]
    e.emit_table('nums_1119', commas([1] + nums))
    for i in range(4):
        e.emit(f'd1119_{i + 1}', ds[i], note='denominator for 1/119')
    assert xs[0].numerator == 2
    e.emit('q1119_1', xs[0].denominator, note='denominator after step 1')

    # 6. The progression 1 mod 6: the orbits coincide with 1 mod 3.
    # 1/77 and 1/119 are least members of their classes: a set counts them once.
    same_steps = 14
    starts6 = {Fraction(3, 17)} | {Fraction(1, r) for r in classes}
    assert {Fraction(1, 77), Fraction(1, 119)} <= starts6
    same = 0
    for x0 in sorted(starts6):
        ds3, _ = orbit(x0, 1, 3, same_steps)
        ds6, _ = orbit(x0, 1, 6, same_steps)
        assert len(ds3) == same_steps and ds3 == ds6, x0
        same += 1
    e.emit_ratio('same_orbits', same, len(starts6),
                 note='distinct starts compared')
    e.emit('same_orbit_steps', same_steps,
           note='input_param:steps compared from each start')

    # 7. The 5 mod 7 companion.
    c57 = [r for r in range(5439) if in_trap57(r)]
    e.check('trap57_two_classes', len(c57) == 2)
    e.emit('trap57_modulus', 3 * 49 * 37, note='input_param:3*7^2*37')
    e.emit_table('trap57_residues', commas(c57))
    cyc = None
    for r in c57:
        for t in range(10):
            Q = r + 5439 * t
            ds, xs = orbit(Fraction(1, Q), 5, 7, 14)
            nums = [1] + [x.numerator for x in xs]
            if cyc is None:
                cyc = nums[:7]
            assert nums[:7] == cyc and nums[7:14] == cyc, (Q, nums)
            assert xs[6].numerator == 1 and in_trap57(xs[6].denominator), Q
            assert xs[13].numerator == 1 and in_trap57(xs[13].denominator), Q
            assert all(a < b for a, b in zip(ds, ds[1:])), Q
    e.emit_table('cycle57', commas(cyc))
    assert len(cyc) == 7
    ds, xs = orbit(Fraction(2, 31), 5, 7, 14)
    nums = [x.numerator for x in xs]
    assert nums[5] == 1 and nums[12] == 1
    assert nums[5:12] == cyc[1:] + [1]
    assert all(a < b for a, b in zip(ds, ds[1:]))
    e.emit_table('nums_231', commas([2] + nums[:13]))
    e.emit('digits231_12', digits(xs[11].denominator),
           note='digits of the denominator after 12 steps')
    e.emit('d231_1', ds[0], note='first denominator chosen for 2/31')
    e.emit('d231_2', ds[1], note='second denominator for 2/31')
    mid = xs[5].denominator
    assert (mid % 2, mid % 9, mid % 49, mid % 37) == (0, 2, 34, 0)
    assert in_trap57(xs[11].denominator)

    # 7b. Exhaustive finite-lift verification of the six-step 5 mod 7 transition.
    triples57 = ((1, 6, 2), (3, 7, 1), (7, 37, 37),
                 (1, 3, 1), (3, 5, 5), (1, 2, 2))
    trap57_mod = 1
    for m_part in (3, 49, 37):
        trap57_mod *= m_part
    mid_mod = 1
    for m_part in (2, 9, 49, 37):
        mid_mod *= m_part
    mid_res = next(r for r in range(mid_mod)
                   if r % 2 == 0 and r % 9 == 2 and r % 49 == 34
                   and r % 37 == 0)
    prod_pg = 1
    for p_step, _, g_step in triples57:
        prod_pg *= p_step * g_step
    assert (trap57_mod * prod_pg) % mid_mod == 0
    lifts57 = (trap57_mod * prod_pg) // mid_mod
    targets57 = set()
    verified_lifts = 0
    for j in range(lifts57):
        q_cur = mid_res + mid_mod * j
        m_cur = mid_mod * lifts57
        for p_step, n_step, g_step in triples57:
            assert m_cur % p_step == 0
            mp = m_cur // p_step
            assert mp % 7 == 0 and mp % n_step == 0
            assert 0 < n_step < 7 * p_step
            assert (q_cur + n_step) % p_step == 0
            d_cur = (q_cur + n_step) // p_step
            assert d_cur % 7 == 5
            assert gcd(q_cur * d_cur, n_step) == g_step
            m_cur = mp // g_step
            q_cur = ((q_cur * d_cur) // g_step) % m_cur
        assert m_cur == trap57_mod
        targets57.add(q_cur)
        verified_lifts += 1
    assert len(targets57) == 1 and verified_lifts == lifts57
    target57 = next(iter(targets57))
    assert target57 in c57
    e.check('trap57_all_lifts_verified', len(targets57) == 1)
    e.emit('trap57_mid_res', mid_res, note='CRT residue of InMid57')
    e.emit('trap57_mid_mod', mid_mod, note='CRT modulus 2*9*49*37 of InMid57')
    e.emit('trap57_lifts', verified_lifts, note='exact lifts prod(pg)/6 verified')
    e.emit('trap57_target', target57, note='single image class mod 5439')

    # 8. Census of fractions p/q, q <= 300, 3 not dividing q.
    qmax = 300
    total = stop = stairn = opened = 0
    longest, longest_at = 0, None
    latest, latest_at = 0, None
    law_bad = 0
    first_stair = None
    for q in range(2, qmax + 1):
        if q % 3 == 0:
            continue
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            total += 1
            kind, k = classify(p, q, 200)
            if kind == 'stop':
                stop += 1
                if k > longest:
                    longest, longest_at = k, (p, q)
                if (k * q - p) % 3 != 0:
                    law_bad += 1
            elif kind == 'stair':
                stairn += 1
                if first_stair is None:
                    first_stair = (p, q)
                    first_stair_count = 0
                if q == first_stair[1]:
                    first_stair_count += 1
                if k > latest:
                    latest, latest_at = k, (p, q)
            else:
                opened += 1
    e.emit('census_total', total, note='reduced p/q, p<q<=qmax')
    e.emit('census_stop', stop, note='stop')
    e.emit('census_stair', stairn, note='reach a trap state')
    assert opened == 0
    e.emit('census_qmax', qmax, note='input_param:census bound')
    e.emit('census_cap', 200, note='input_param:census step cap')
    e.emit('census_longest', longest, note='longest stopping sum')
    e.emit('census_longest_p', longest_at[0], note='numerator')
    e.emit('census_longest_q', longest_at[1], note='denominator')
    e.emit('census_latest', latest, note='latest entry step')
    e.emit('census_latest_p', latest_at[0], note='numerator')
    e.emit('census_latest_q', latest_at[1], note='denominator')
    assert law_bad == 0
    assert first_stair == (3, 17) and first_stair_count == 1

    # 9. The invariant of the earlier pull request against the 22 classes.
    pr = sorted({(6 * c - 1) % 1050 for c in range(175)
                 if c % 7 == 6 and (c % 5 == 0 or c % 25 == 18)})
    assert set(pr) <= set(classes)
    rest = [r for r in classes if r not in pr]
    e.emit_ratio('pr_cover', len(pr), len(classes), note='covered classes')
    e.emit_table('pr_residues', commas(pr))
    e.emit_ratio('pr_rest', len(rest), len(classes), note='not covered')
    r0 = len([r for r in rest if r % 7 == 0])
    r5 = len([r for r in rest if r % 7 == 5])
    assert r0 + r5 == len(rest) and 77 in rest
    e.emit_ratio('pr_rest0', r0, len(rest), note='uncovered, 0 mod 7')
    e.emit_ratio('pr_rest5', r5, len(rest), note='uncovered, 5 mod 7')
    assert 6 * 20 - 1 == 119 and 119 in pr
    _, xs = orbit(Fraction(3, 17), 1, 3, 12)
    states = {i + 1: x.denominator % 1050 for i, x in enumerate(xs)
              if x.numerator == 1}
    first317 = min(states)
    assert first317 == 4
    e.emit('s317_first_cls', states[first317], note='its class mod 1050')
    assert states[first317] in pr
    _, xs = orbit(Fraction(1, 77), 1, 3, 12)
    states = {i + 1: x.denominator % 1050 for i, x in enumerate(xs)
              if x.numerator == 1}
    first177 = min(states)
    assert first177 == 6
    assert states[first177] == 119
    assert 77 not in pr and states[first177] in pr

    e.save()


if __name__ == '__main__':
    main()
