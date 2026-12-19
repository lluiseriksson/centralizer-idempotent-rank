"""Exact zero-float verification of the rank of T(X, P, S) and C(e) in T(X).

Uses exclusively exact integer, tuple, dict, set, and deque operations.
No floating-point literals, float(), math module, or numerical approximations.
"""

from collections import deque
import itertools
import json
import os


def factorial(n):
    res = 1
    for i in range(2, n + 1):
        res = res * i
    return res


def comp(f, g):
    """Left-to-right composition: x(fg) = (xf)g."""
    return tuple(g[x] for x in f)


def s_inv(p):
    q = [0] * len(p)
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)


def s_conj(g, h):
    return comp(comp(s_inv(h), g), h)


def s_comm(g, h):
    return comp(comp(s_inv(g), s_inv(h)), comp(g, h))


def perm_sgn(p):
    s = 0
    ln = len(p)
    for i in range(ln):
        for j in range(i + 1, ln):
            if p[i] > p[j]:
                s ^= 1
    return s


def cyc(n, start=0, length=None):
    if length is None:
        length = n
    p = list(range(n))
    for i in range(length):
        p[start + i] = start + (i + 1) % length
    return tuple(p)


def swap_perm(n, i=0, j=1):
    p = list(range(n))
    p[i], p[j] = p[j], p[i]
    return tuple(p)


def id_perm(n):
    return tuple(range(n))


def wr_mul(p, q):
    gp, pip = p
    gq, piq = q
    m = len(pip)
    return (
        tuple(comp(gp[i], gq[pip[i]]) for i in range(m)),
        comp(pip, piq),
    )


def wr_inv(p):
    gp, pip = p
    ipi = s_inv(pip)
    m = len(pip)
    return (tuple(s_inv(gp[ipi[i]]) for i in range(m)), ipi)


def wr_pow(p, k):
    m = len(p[1])
    a = len(p[0][0])
    res = (tuple(id_perm(a) for _ in range(m)), id_perm(m))
    base = p
    e = k
    while e > 0:
        if e & 1:
            res = wr_mul(res, base)
        base = wr_mul(base, base)
        e >>= 1
    return res


def wr_conj(g, h):
    return wr_mul(wr_mul(wr_inv(h), g), h)


def wr_comm(g, h):
    return wr_mul(wr_mul(wr_inv(g), wr_inv(h)), wr_mul(g, h))


def make_blocks(block_sizes):
    blocks = []
    sec = []
    idx = 0
    for k in block_sizes:
        blocks.append(list(range(idx, idx + k)))
        sec.append(idx)
        idx += k
    return idx, blocks, sec


def profile_invariants(block_sizes):
    counts = {}
    for k in block_sizes:
        counts[k] = counts.get(k, 0) + 1
    B = sorted(counts.keys())
    r = len(B)
    t = counts.get(1, 0)
    u = counts.get(2, 0)
    p = sum(1 for s in B if s >= 3 and counts[s] >= 2)
    q = sum(1 for s in B if s >= 3 and counts[s] == 1)
    K = p + q
    n_ge2 = sum(1 for s in B if s >= 2)
    L = sum(1 for s in B if s >= 2 and (s - 1) not in counts)
    g_u = 1 if u >= 2 else 0
    g_t = 1 if t >= 2 else 0
    gp_u = 1 if u >= 1 else 0
    gp_t = 1 if t >= 1 else 0
    u_order = factorial(t) * factorial(u)
    for s in B:
        if s >= 3:
            c = counts[s]
            u_order = u_order * (factorial(s - 1) ** c) * factorial(c)
    d_ab = 2 * p + q + g_u + g_t
    if u_order <= 2:
        r_u = 1
    else:
        r_u = d_ab if d_ab >= 2 else 2
    r_sig = K + L + r - 1
    r_col = (r * (r - 1)) // 2 + p + g_u + g_t
    return {
        "B": B,
        "counts": counts,
        "r": r,
        "t": t,
        "u": u,
        "p": p,
        "q": q,
        "K": K,
        "n_ge2": n_ge2,
        "L": L,
        "g_u": g_u,
        "g_t": g_t,
        "gp_u": gp_u,
        "gp_t": gp_t,
        "d_ab": d_ab,
        "u_order": u_order,
        "r_U": r_u,
        "r_Sigma_U": r_sig,
        "r_T_Sigma": r_col,
        "r_total": r_u + r_sig + r_col,
    }


def exact_cardinalities(block_sizes):
    m = len(block_sizes)
    inv = profile_invariants(block_sizes)
    u_card = inv["u_order"]
    sig_card = 0
    for alpha in itertools.permutations(range(m)):
        prod = 1
        for i, k in enumerate(block_sizes):
            prod = prod * (block_sizes[alpha[i]] ** (k - 1))
        sig_card += prod
    t_card = 0
    for alpha in itertools.product(range(m), repeat=m):
        prod = 1
        for i, k in enumerate(block_sizes):
            prod = prod * (block_sizes[alpha[i]] ** (k - 1))
        t_card += prod
    return u_card, sig_card, t_card


def build_unit_generators(block_sizes):
    """Exact generating set of U = S(X, P, S) of size r_U (from Theorem 3.3)."""
    n, blocks, sec = make_blocks(block_sizes)
    inv = profile_invariants(block_sizes)
    counts = inv["counts"]
    by_size = {}
    for i, b in enumerate(blocks):
        by_size.setdefault(len(b), []).append(i)

    def embed_perm_on_blocks(idxs, perm_blocks):
        g = list(range(n))
        for pos, src_i in enumerate(idxs):
            dst_i = idxs[perm_blocks[pos]]
            for x, y in zip(blocks[src_i], blocks[dst_i]):
                g[x] = y
        return tuple(g)

    def embed_perm_in_block(bi, perm_r):
        g = list(range(n))
        b = blocks[bi]
        for pos in range(len(b) - 1):
            g[b[1 + pos]] = b[1 + perm_r[pos]]
        return tuple(g)

    def embed_wr(idxs, base_perms, top_perm):
        g = list(range(n))
        for pos, src_i in enumerate(idxs):
            dst_i = idxs[top_perm[pos]]
            b_src = blocks[src_i]
            b_dst = blocks[dst_i]
            g[b_src[0]] = b_dst[0]
            bp = base_perms[pos]
            for j in range(len(b_src) - 1):
                g[b_src[1 + j]] = b_dst[1 + bp[j]]
        return tuple(g)

    def wr_two_gens(s):
        idxs = by_size[s]
        a = s - 1
        m = len(idxs)
        tau_a = swap_perm(a, 0, 1)
        rho_a = cyc(a, 0, a) if a % 2 == 1 else cyc(a, 1, a - 1)
        id_a = id_perm(a)
        if m == 2:
            x = embed_wr(idxs, (tau_a, id_a), id_perm(2))
            y = embed_wr(idxs, (rho_a, id_a), swap_perm(2, 0, 1))
            return x, y
        if m % 2 == 0:
            gx = [id_a] * m
            gx[0] = tau_a
            gy = [id_a] * m
            gy[2] = rho_a
            x = embed_wr(idxs, tuple(gx), cyc(m, 1, m - 1))
            y = embed_wr(idxs, tuple(gy), swap_perm(m, 0, 1))
            return x, y
        gx = [id_a] * m
        gx[0] = rho_a
        gy = [id_a] * m
        gy[0] = tau_a
        x = embed_wr(idxs, tuple(gx), cyc(m, 1, m - 1))
        y = embed_wr(idxs, tuple(gy), swap_perm(m, 0, 1))
        return x, y

    if inv["u_order"] == 1:
        return [id_perm(n)]

    wr_sizes = [s for s in inv["B"] if s >= 3 and counts[s] >= 2]
    sym_factors = []
    for s in inv["B"]:
        if s >= 3 and counts[s] == 1:
            sym_factors.append(("in_block", by_size[s][0], s - 1))
    if inv["u"] >= 2:
        sym_factors.append(("blocks", by_size[2], inv["u"]))
    if inv["t"] >= 2:
        sym_factors.append(("blocks", by_size[1], inv["t"]))

    def sym_action(fac, perm):
        kind, ref, _ = fac
        if kind == "in_block":
            return embed_perm_in_block(ref, perm)
        return embed_perm_on_blocks(ref, perm)

    k = len(wr_sizes)
    v = len(sym_factors)
    gens = []

    if k == 0 and v == 1:
        fac = sym_factors[0]
        d = fac[2]
        if d == 2:
            return [sym_action(fac, swap_perm(2, 0, 1))]
        return [sym_action(fac, swap_perm(d, 0, 1)), sym_action(fac, cyc(d, 0, d))]

    if v == 1:
        for s in wr_sizes[:-1]:
            x, y = wr_two_gens(s)
            gens.extend([x, y])
        x, y = wr_two_gens(wr_sizes[-1])
        fac = sym_factors[0]
        d = fac[2]
        gens.append(x)
        gens.append(comp(y, sym_action(fac, cyc(d, 0, d))))
        gens.append(sym_action(fac, swap_perm(d, 0, 1)))
        return gens

    for s in wr_sizes:
        x, y = wr_two_gens(s)
        gens.extend([x, y])

    if v >= 2:
        for i in range(v):
            j = (i + 1) % v
            di = sym_factors[i][2]
            dj = sym_factors[j][2]
            zi = cyc(dj, 0, dj) if dj % 2 == 1 else cyc(dj, 1, dj - 1)
            gi = comp(sym_action(sym_factors[i], swap_perm(di, 0, 1)), sym_action(sym_factors[j], zi))
            gens.append(gi)
    return gens


def build_sigma_rel_generators(block_sizes):
    """Exact relative generating set of Sigma over U of size K + L + r - 1."""
    n, blocks, _ = make_blocks(block_sizes)
    inv = profile_invariants(block_sizes)
    B = inv["B"]
    Bset = set(B)
    gens = []
    for s in B:
        if s >= 2 and not (s == 2 and 1 in Bset):
            i = block_sizes.index(s)
            g = list(range(n))
            g[blocks[i][1]] = blocks[i][0]
            gens.append(tuple(g))
    for s in B:
        if s >= 3 and (s - 1) not in Bset:
            i = block_sizes.index(s)
            g = list(range(n))
            g[blocks[i][2]] = blocks[i][1]
            gens.append(tuple(g))
    for idx in range(len(B) - 1):
        b, a = B[idx], B[idx + 1]
        ia = block_sizes.index(a)
        ib = block_sizes.index(b)
        g = list(range(n))
        g[blocks[ia][0]] = blocks[ib][0]
        if b == 1:
            for x in blocks[ia][1:]:
                g[x] = blocks[ib][0]
        else:
            for pos, x in enumerate(blocks[ia][1:]):
                g[x] = blocks[ib][1 + (pos if pos < b - 1 else b - 2)]
        g[blocks[ib][0]] = blocks[ia][0]
        for pos, x in enumerate(blocks[ib][1:]):
            g[x] = blocks[ia][1 + pos]
        gens.append(tuple(g))
    return gens


def build_collapse_rel_generators(block_sizes):
    """Exact relative generating set of T over Sigma of size C(r, 2) + p + g(u) + g(t)."""
    n, blocks, _ = make_blocks(block_sizes)
    m = len(block_sizes)
    seen = {}
    for i in range(m):
        for j in range(m):
            if i == j:
                continue
            a, b = block_sizes[i], block_sizes[j]
            if a <= b and (a, b) not in seen:
                g = list(range(n))
                for pos, x in enumerate(blocks[i]):
                    g[x] = blocks[j][pos]
                seen[(a, b)] = tuple(g)
    return [seen[k] for k in sorted(seen.keys())]


def closure_size(gens, limit=None):
    seen = set(gens)
    q = deque(gens)
    while q:
        a = q.popleft()
        for g in gens:
            c = comp(a, g)
            if c not in seen:
                seen.add(c)
                q.append(c)
                if limit is not None and len(seen) == limit:
                    return len(seen)
    return len(seen)


def closure_set(gens):
    seen = set(gens)
    q = deque(gens)
    while q:
        a = q.popleft()
        for g in gens:
            c = comp(a, g)
            if c not in seen:
                seen.add(c)
                q.append(c)
    return seen


def all_partitions(n):
    def rec(rem, mx):
        if rem == 0:
            yield ()
            return
        for v in range(min(rem, mx), 0, -1):
            for rest in rec(rem - v, v):
                yield (v,) + rest
    yield from rec(n, n)


def verify_centralizer_bijection(block_sizes):
    n, blocks, sec = make_blocks(block_sizes)
    # Build idempotent e mapping every element of block i to sec[i]
    e = [0] * n
    for i, b in enumerate(blocks):
        for x in b:
            e[x] = sec[i]
    e = tuple(e)
    assert comp(e, e) == e
    # Enumerate T(X, P, S) directly
    m = len(block_sizes)
    t_elems = set()
    for alpha in itertools.product(range(m), repeat=m):
        choices = []
        for i, b in enumerate(blocks):
            choices.append([sec[alpha[i]]])
            for _ in range(len(b) - 1):
                choices.append(blocks[alpha[i]])
        for f in itertools.product(*choices):
            t_elems.add(f)
    # Check every f in T(X, P, S) satisfies fe = ef
    for f in t_elems:
        assert comp(f, e) == comp(e, f), f"Failed fe=ef for {f}"
    # For n <= 5, enumerate ALL n^n functions in T_n and verify C(e) == T(X, P, S)!
    if n <= 5:
        c_elems = set()
        for f in itertools.product(range(n), repeat=n):
            if comp(f, e) == comp(e, f):
                c_elems.add(f)
        assert c_elems == t_elems, f"C(e) != T(X,P,S) for {block_sizes}"
    return len(t_elems)


def verify_exact_min_rank_brute(block_sizes):
    """For very small partitions, brute-force prove no smaller generating set exists."""
    n, blocks, sec = make_blocks(block_sizes)
    m = len(block_sizes)
    inv = profile_invariants(block_sizes)
    u_card, sig_card, t_card = exact_cardinalities(block_sizes)

    # Enumerate U, Sigma\U, T\Sigma
    u_all = []
    sig_only = []
    t_only = []
    for alpha in itertools.product(range(m), repeat=m):
        is_bij = len(set(alpha)) == m
        choices = []
        for i, b in enumerate(blocks):
            choices.append([sec[alpha[i]]])
            for _ in range(len(b) - 1):
                choices.append(blocks[alpha[i]])
        for f in itertools.product(*choices):
            if is_bij:
                if len(set(f)) == n:
                    u_all.append(f)
                else:
                    sig_only.append(f)
            else:
                t_only.append(f)
    assert len(u_all) == u_card
    assert len(sig_only) == sig_card - u_card
    assert len(t_only) == t_card - sig_card

    # 1. Verify U exact minimum semigroup rank
    r_u = inv["r_U"]
    for k in range(1, r_u):
        for comb in itertools.combinations(u_all, k):
            assert closure_size(comb, u_card) < u_card, f"{block_sizes}: U generated by {k} < {r_u}"

    # 2. Verify Sigma : U exact minimum relative rank using U x U orbit reps
    u_set = set(u_all)
    if sig_only:
        orbs = []
        oseen = set()
        for x in sig_only:
            if x in oseen:
                continue
            orb = {comp(comp(a, x), b) for a in u_all for b in u_all}
            orbs.append(x)
            oseen |= orb
        r_s = inv["r_Sigma_U"]
        # Test exact non-existence for sizes < r_s when search space is manageable
        total_combos = 0
        ok_search = True
        for k in range(1, r_s):
            cnt = 1
            for i in range(k):
                cnt = cnt * (len(orbs) - i) // (i + 1)
            total_combos += cnt
        if total_combos <= 3000:
            for k in range(1, r_s):
                for comb in itertools.combinations(orbs, k):
                    assert closure_size(tuple(u_all) + comb, sig_card) < sig_card, (
                        f"{block_sizes}: Sigma:U generated by {k} < {r_s}"
                    )
        else:
            ok_search = False
    else:
        ok_search = True

    # 3. Verify T : Sigma exact minimum relative rank using U x U orbit reps in T\Sigma
    sig_all = u_all + sig_only
    if t_only and inv["r_T_Sigma"] <= 3:
        orbs_t = []
        oseen = set()
        for x in t_only:
            if x in oseen:
                continue
            orb = {comp(comp(a, x), b) for a in u_all for b in u_all}
            orbs_t.append(x)
            oseen |= orb
        r_t = inv["r_T_Sigma"]
        total_combos = 0
        for k in range(1, r_t):
            cnt = 1
            for i in range(k):
                cnt = cnt * (len(orbs_t) - i) // (i + 1)
            total_combos += cnt
        if total_combos <= 1500:
            for k in range(1, r_t):
                for comb in itertools.combinations(orbs_t, k):
                    assert closure_size(tuple(sig_all) + comb, t_card) < t_card, (
                        f"{block_sizes}: T:Sigma generated by {k} < {r_t}"
                    )
    return ok_search


def verify_counting_identities_all_partitions(max_n=20):
    checked = 0
    for n in range(1, max_n + 1):
        for ps in all_partitions(n):
            inv = profile_invariants(ps)
            B = inv["B"]
            r = inv["r"]
            p, q, t, u = inv["p"], inv["q"], inv["t"], inv["u"]
            K, n_ge2, L = inv["K"], inv["n_ge2"], inv["L"]
            g_u, g_t = inv["g_u"], inv["g_t"]
            gp_u, gp_t = inv["gp_u"], inv["gp_t"]
            # Check Layer 2 identities
            assert r == p + q + gp_u + gp_t
            assert n_ge2 == p + q + gp_u
            num_adj = sum(1 for i in range(r - 1) if B[i + 1] - B[i] == 1)
            num_gaps = sum(1 for i in range(r - 1) if B[i + 1] - B[i] >= 2)
            assert num_adj + num_gaps == r - 1
            assert num_adj == n_ge2 - L
            assert (n_ge2 + K) + num_gaps == K + L + r - 1
            assert K + L + r - 1 == 2 * p + 2 * q + gp_u + gp_t + L - 1
            # Check Layer 3 unordered pairs count
            pair_set = set()
            for i in range(len(ps)):
                for j in range(i + 1, len(ps)):
                    a, b = ps[i], ps[j]
                    pair_set.add((a, b) if a <= b else (b, a))
            assert len(pair_set) == (r * (r - 1)) // 2 + p + g_u + g_t
            # Check Corollary 1.2 (Problem 1: uniform size 2)
            if B == [2]:
                expected = 2 if u == 1 else (3 if u == 2 else 4)
                assert inv["r_total"] == expected
            # Check Corollary 1.3 (Problem 2: uniform size k)
            if r == 1:
                k = B[0]
                m = len(ps)
                if k == 1:
                    expected = 1 if m == 1 else (2 if m == 2 else 3)
                elif k == 2:
                    expected = 2 if m == 1 else (3 if m == 2 else 4)
                else:
                    if m == 1:
                        expected = 3 if k == 3 else 4
                    else:
                        expected = 5
                assert inv["r_total"] == expected
            # Check Corollary 1.4 (Problem 3: regular T(X, P, S))
            if all(s <= 2 for s in B):
                if u >= 1 and t >= 1:
                    if u == 1 and t == 1:
                        expected = 3
                    elif (u == 2 and t == 1) or (u == 1 and t == 2):
                        expected = 4
                    elif (u >= 3 and t == 1) or (u == 1 and t >= 3):
                        expected = 5
                    else:
                        expected = 6
                    assert inv["r_total"] == expected
            elif len([x for x in ps if x >= 3]) == 1 and u == 0 and t >= 1:
                k = max(ps)
                if k == 3 and t == 1:
                    expected = 5
                elif k >= 4 and t == 1:
                    expected = 6
                else:
                    expected = 7
                assert inv["r_total"] == expected
            checked += 1
    return checked


def verify_wr_self_contained_proof():
    """Verify the explicit 2-generator proof of S_a wr S_m for all a in 2..8, m in 2..9."""
    # 1. A_a generation from c0 = [tau_a, rho_a^{-1} tau_a rho_a] and rho_a-conjugates
    a_checks = 0
    for a in range(3, 10):
        tau_a = swap_perm(a, 0, 1)
        rho_a = cyc(a, 0, a) if a % 2 == 1 else cyc(a, 1, a - 1)
        c0 = s_comm(tau_a, s_conj(tau_a, rho_a))
        expected = (1, 2, 0) + tuple(range(3, a)) if a % 2 == 1 else (2, 0, 1) + tuple(range(3, a))
        assert c0 == expected, f"a={a}: c0={c0} != {expected}"
        # Build all consecutive 3-cycles via conjugation by rho_a
        conjs = [c0]
        cur = c0
        for _ in range(a):
            cur = s_conj(cur, rho_a)
            if cur not in conjs:
                conjs.append(cur)
        if a <= 7:
            cl = closure_set(tuple(conjs))
            assert len(cl) == factorial(a) // 2
        a_checks += 1

    # 2. Verify explicit (x, y) isolation identities across m=2, even m>=4, odd m>=3
    wr_checks = 0
    full_wr_verified = []
    for a in range(2, 9):
        tau_a = swap_perm(a, 0, 1)
        rho_a = cyc(a, 0, a) if a % 2 == 1 else cyc(a, 1, a - 1)
        id_a = id_perm(a)
        for m in range(2, 10):
            if m == 2:
                x = ((tau_a, id_a), id_perm(2))
                y = ((rho_a, id_a), swap_perm(2, 0, 1))
                y2 = wr_pow(y, 2)
                assert y2 == ((rho_a, rho_a), id_perm(2))
            elif m % 2 == 0:
                gx = [id_a] * m
                gx[0] = tau_a
                gy = [id_a] * m
                gy[2] = rho_a
                x = (tuple(gx), cyc(m, 1, m - 1))
                y = (tuple(gy), swap_perm(m, 0, 1))
                xm = wr_pow(x, m - 1)
                assert xm[1] == id_perm(m) and xm[0][0] == tau_a
                assert all(xm[0][i] == id_a for i in range(1, m))
                y2 = wr_pow(y, 2)
                assert y2[1] == id_perm(m) and y2[0][2] == comp(rho_a, rho_a)
                assert all(y2[0][i] == id_a for i in range(m) if i != 2)
                t2 = wr_conj(wr_conj(xm, y), x)
                assert t2[1] == id_perm(m) and t2[0][2] == tau_a
                assert all(t2[0][i] == id_a for i in range(m) if i != 2)
            else:
                gx = [id_a] * m
                gx[0] = rho_a
                gy = [id_a] * m
                gy[0] = tau_a
                x = (tuple(gx), cyc(m, 1, m - 1))
                y = (tuple(gy), swap_perm(m, 0, 1))
                y2 = wr_pow(y, 2)
                assert y2[1] == id_perm(m)
                assert [perm_sgn(g) for g in y2[0]] == [1, 1] + [0] * (m - 2)
                xy = wr_mul(x, y)
                xym = wr_pow(xy, m)
                assert xym[1] == id_perm(m)
                assert all(perm_sgn(g) == 1 for g in xym[0])
                if a >= 3:
                    w = wr_comm(y2, wr_conj(y2, x))
                    assert w[1] == id_perm(m)
                    assert all(w[0][i] == id_a for i in range(1, m))
                    expected_c0 = (1, 2, 0) + tuple(range(3, a)) if a % 2 == 1 else (2, 0, 1) + tuple(range(3, a))
                    assert w[0][0] == expected_c0
            wr_checks += 1
            # Full closure check for small wreath products
            sz = (factorial(a) ** m) * factorial(m)
            if sz <= 32000:
                seen = {x, y}
                q = deque([x, y])
                while q:
                    cur = q.popleft()
                    for g in (x, y):
                        nx = wr_mul(cur, g)
                        if nx not in seen:
                            seen.add(nx)
                            q.append(nx)
                assert len(seen) == sz, f"S_{a} wr S_{m}: {len(seen)} != {sz}"
                full_wr_verified.append((a, m, sz))
    return a_checks, wr_checks, full_wr_verified


def verify_elementary_merge_identities():
    """Verify both branches (|P_j| <= |P_c| and |P_j| > |P_c|) of Lemma 5.2."""
    # Case 1: |P_j| <= |P_c| on (4, 2) with j=1 (size 2), c=0 (size 4)
    for ps, j, c in [((4, 2), 1, 0), ((4, 3), 1, 0), ((4, 2), 0, 1), ((4, 3), 0, 1), ((5, 2), 0, 1), ((5, 3), 0, 1)]:
        n, blocks, sec = make_blocks(ps)
        pj, pc = blocks[j], blocks[c]
        a, b = len(pj), len(pc)
        # Test multiple section-preserving maps phi: P_j -> P_c
        test_phis = []
        # 1. constant to s_c
        test_phis.append({x: pc[0] for x in pj})
        # 2. prefix map
        phi2 = {pj[0]: pc[0]}
        for pos, x in enumerate(pj[1:]):
            phi2[x] = pc[1 + (pos if pos < b - 1 else b - 2)]
        test_phis.append(phi2)
        # 3. reversed / non-monotone map hitting s_c once if possible
        phi3 = {pj[0]: pc[0]}
        for pos, x in enumerate(pj[1:]):
            phi3[x] = pc[0] if pos == 0 else pc[b - 1 - ((pos - 1) % (b - 1))]
        test_phis.append(phi3)

        for phi in test_phis:
            target = list(range(n))
            for x in pj:
                target[x] = phi[x]
            target = tuple(target)
            if a <= b:
                # Factor phi = psi . iota . tau
                iota = {pj[pos]: pc[pos] for pos in range(a)}
                im_vals = [phi[x] for x in pj[1:] if phi[x] != pc[0]]
                uniq = []
                for v in im_vals:
                    if v not in uniq:
                        uniq.append(v)
                # tau sends pc[1+k] -> uniq[k]
                used = set(uniq)
                rest = [y for y in pc[1:] if y not in used]
                tau_list = list(range(n))
                for k, v in enumerate(uniq):
                    tau_list[pc[1 + k]] = v
                for k, v in enumerate(rest):
                    tau_list[pc[1 + len(uniq) + k]] = v
                tau = tuple(tau_list)
                tau_inv = s_inv(tau)
                # psi maps pj[pos] to pj[0] if phi=pc[0], else pj[1+uniq.index(phi)]
                psi_list = list(range(n))
                for x in pj[1:]:
                    if phi[x] == pc[0]:
                        psi_list[x] = pj[0]
                    else:
                        psi_list[x] = pj[1 + uniq.index(phi[x])]
                psi = tuple(psi_list)
                m_jc = list(range(n))
                for x in pj:
                    m_jc[x] = iota[x]
                m_jc = tuple(m_jc)
                got = comp(comp(comp(psi, tau_inv), m_jc), tau)
                assert got == target, f"Case <= failed for {ps}, {j}->{c}"
            else:
                # a > b: M_{j->c, phi} = alpha . M_{c->j, gamma} . sw_{j,c}
                gamma = {pc[pos]: pj[pos] for pos in range(b)}
                alpha_list = list(range(n))
                for x in pj:
                    alpha_list[x] = gamma[phi[x]]
                alpha = tuple(alpha_list)
                m_cj = list(range(n))
                for x in pc:
                    m_cj[x] = gamma[x]
                m_cj = tuple(m_cj)
                sw = list(range(n))
                for pos in range(b):
                    sw[pj[pos]] = pc[pos]
                    sw[pc[pos]] = pj[pos]
                for pos in range(b, a):
                    sw[pj[pos]] = pc[0]
                sw = tuple(sw)
                got = comp(comp(alpha, m_cj), sw)
                assert got == target, f"Case > failed for {ps}, {j}->{c}"


def main():
    summary = {}

    # 1. Centralizer bijection C(e) == T(X, P, S) for all partitions of n <= 5
    bij_count = 0
    for n in range(1, 6):
        for ps in all_partitions(n):
            verify_centralizer_bijection(ps)
            bij_count += 1
    summary["centralizer_bijection_partitions_n_le_5"] = bij_count
    print(f"[1] Centralizer bijection C(e) == T(X,P,S) verified on {bij_count} partitions (all n<=5).")

    # 2. Exact counting identities & all 4 corollaries for all partitions of n <= 20
    id_count = verify_counting_identities_all_partitions(20)
    summary["counting_identity_partitions_n_le_20"] = id_count
    print(f"[2] Counting identities and Corollaries 1.2-1.4 verified on {id_count} partitions (all n<=20).")

    # 3. Self-contained 2-generator proof for S_a wr S_m (a in 2..8, m in 2..9)
    a_chk, wr_chk, full_wr = verify_wr_self_contained_proof()
    summary["wr_a_checks"] = a_chk
    summary["wr_pair_checks"] = wr_chk
    summary["wr_full_closures"] = full_wr
    print(f"[3] S_a wr S_m proof verified: {a_chk} A_a checks, {wr_chk} pair checks, {len(full_wr)} full closures.")

    # 4. Elementary merge identities (both |P_j| <= |P_c| and |P_j| > |P_c|)
    verify_elementary_merge_identities()
    summary["elementary_merge_identities"] = "PASS"
    print("[4] Elementary merge identities (both <= and > branches) verified.")

    # 5. Full closure verification of exact-size generating sets on U, Sigma, and T!
    layer_records = []
    # Full T closure on all partitions with |T| <= 12000
    full_t_cases = [
        (1,), (2,), (1, 1), (2, 1), (2, 2), (3,), (3, 1), (2, 1, 1),
        (3, 2), (2, 2, 1), (2, 2, 2), (3, 1, 1), (2, 1, 1, 1),
        (4,), (4, 1), (3, 3), (3, 2, 1), (4, 2), (3, 3, 1), (3, 2, 2),
        (2, 2, 2, 1), (4, 3), (4, 1, 1), (4, 2, 1), (3, 3, 2),
        (2, 2, 1, 1), (2, 1, 1, 1, 1), (2, 2, 2, 2), (3, 1, 1, 1),
        (4, 2, 2), (4, 3, 1), (3, 2, 1, 1),
    ]
    for ps in full_t_cases:
        inv = profile_invariants(ps)
        u_card, sig_card, t_card = exact_cardinalities(ps)
        ug = build_unit_generators(ps)
        sg = build_sigma_rel_generators(ps)
        tg = build_collapse_rel_generators(ps)
        assert len(ug) == inv["r_U"], f"{ps}: len(ug)={len(ug)} != {inv['r_U']}"
        assert len(sg) == inv["r_Sigma_U"], f"{ps}: len(sg)={len(sg)} != {inv['r_Sigma_U']}"
        assert len(tg) == inv["r_T_Sigma"], f"{ps}: len(tg)={len(tg)} != {inv['r_T_Sigma']}"
        # Check U closure
        if u_card <= 20000:
            gu = closure_size(ug, u_card)
            assert gu == u_card, f"{ps}: |<ug>|={gu} != {u_card}"
        else:
            gu = None
        # Check Sigma closure
        if sig_card <= 15000:
            gs = closure_size(ug + sg, sig_card)
            assert gs == sig_card, f"{ps}: |<ug,sg>|={gs} != {sig_card}"
        else:
            gs = None
        # Check full T closure
        if t_card <= 12000:
            gt = closure_size(ug + sg + tg, t_card)
            assert gt == t_card, f"{ps}: |<ug,sg,tg>|={gt} != {t_card}"
        else:
            gt = None
        rec = {
            "partition": list(ps),
            "n": sum(ps),
            "m": len(ps),
            "U_card": u_card,
            "Sigma_card": sig_card,
            "T_card": t_card,
            "r_U": inv["r_U"],
            "r_Sigma_U": inv["r_Sigma_U"],
            "r_T_Sigma": inv["r_T_Sigma"],
            "r_total": inv["r_total"],
            "U_closed": gu is not None,
            "Sigma_closed": gs is not None,
            "T_closed": gt is not None,
        }
        layer_records.append(rec)
        print(
            f"  ps={str(ps):<16} |U|={u_card:<6} |Sig|={sig_card:<7} |T|={t_card:<8} "
            f"r=({inv['r_U']},{inv['r_Sigma_U']},{inv['r_T_Sigma']})={inv['r_total']:<2} "
            f"ok=({gu is not None},{gs is not None},{gt is not None})"
        )
    summary["layer_records"] = layer_records

    # 6. Brute-force optimality (no smaller generating set exists) for small cases
    brute_cases = [(1,), (2,), (1, 1), (2, 1), (2, 2), (3,), (3, 1), (2, 1, 1), (3, 2), (2, 2, 1)]
    for ps in brute_cases:
        verify_exact_min_rank_brute(ps)
    summary["brute_min_rank_cases"] = [list(p) for p in brute_cases]
    print(f"[6] Brute-force minimality verified on {len(brute_cases)} small partitions.")

    # Save exact JSON summary (zero floats anywhere!)
    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "verification_summary.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, indent=2)
    print(f"ALL CHECKS PASSED. Wrote {out_path}")


if __name__ == "__main__":
    main()
