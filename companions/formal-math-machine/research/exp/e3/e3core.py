"""E3 core: exact acceptance probabilities, the canonical Aaronson-Ambainis simulator, and
structure statistics of its bad-input set.  Single process, single BLAS thread, numpy only.

Conventions
-----------
Input X in {0,1}^N is identified with the integer x = sum_i X_i 2^i (bit i of the index = X_i).
pm-sign variables X_i^pm = (-1)^{X_i}.  Fourier: p(x) = sum_S phat(S) chi_S(x), phat = WHT(p)/2^N.
Influence (standard / Turturean normalisation): Inf_i(p) = E[(p(X)-p(X^i))^2]/4 = sum_{S ni i} phat(S)^2.
Var(p) = E[(p-Ep)^2] = sum_{S != empty} phat(S)^2.
"""
import os, math, itertools
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
           "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np

C_TT = math.sqrt(15.0) / (500.0 * math.pi ** 4)      # Turturean Thm 1.1 constant (f: [-1,1]^n -> [-1,1])
_BITS = {}


def bits(k):
    """(2^k, k) 0/1 table, column i = bit i of the row index."""
    if k not in _BITS:
        _BITS[k] = ((np.arange(1 << k, dtype=np.int64)[:, None] >> np.arange(k, dtype=np.int64)[None, :]) & 1)
    return _BITS[k]


def sgn_table(N):
    return (1 - 2 * bits(N)).astype(np.int64)


def hadamard_matrix(n):
    k = 1 << n
    x = np.arange(k)
    z = x[:, None] & x[None, :]
    par = np.zeros_like(z)
    for b in range(n):
        par ^= (z >> b) & 1
    return 1 - 2 * par


def walsh(f):
    """Normalised Walsh-Hadamard transform of a 1-D array of length 2^k (bit a of index <-> axis a)."""
    f = np.asarray(f, dtype=np.float64)
    m = f.shape[0]
    k = round(math.log2(m))
    assert 1 << k == m
    base = f.reshape([2] * k).copy()
    for ax in range(k):
        w = np.moveaxis(base, ax, 0)
        v0 = w[0].copy()
        v1 = w[1].copy()
        w[0] = v0 + v1
        w[1] = v0 - v1
    return base.reshape(-1) / m


def walsh_last_axes(a, n):
    """WHT (unnormalised) of array a over its last n axes (each of size 2)."""
    base = np.array(a, dtype=np.float64, copy=True)
    nax = base.ndim
    for ax in range(nax - n, nax):
        w = np.moveaxis(base, ax, 0)
        v0 = w[0].copy()
        v1 = w[1].copy()
        w[0] = v0 + v1
        w[1] = v0 - v1
    return base


def degree_set_masks(N, maxdeg):
    """Boolean mask per degree d <= maxdeg over the 2^N Fourier sets S (index = bitmask of S)."""
    w = bits(N).sum(1)
    return [w == d for d in range(maxdeg + 1)]


# ----------------------------------------------------------------------------------------------
# Quantum circuits (batched exact state-vector simulation over all inputs at once)
# ----------------------------------------------------------------------------------------------
def simulate_queries(Xsgn, Us, q, n_addr, chunk=1 << 16):
    """Random-access phase-oracle algorithm: psi = U_0|0>; for t=1..T: oracle (phase (-1)^x_i on |i>),
    then U_t.  Accept iff qubit 0 is measured 1.  Xsgn: (B, 2^n_addr) +-1 input tables.
    Us: list of (2^q, 2^q) unitaries, Us[0] acts first; len(Us) = T+1.  Returns p (B,)."""
    B = Xsgn.shape[0]
    out = np.empty(B)
    wa = q - n_addr
    for s in range(0, B, chunk):
        e = min(B, s + chunk)
        psi = np.tile(Us[0][:, 0], (e - s, 1)).astype(np.complex128)
        for t in range(1, len(Us)):
            psi = psi.reshape(e - s, 1 << wa, 1 << n_addr) * Xsgn[s:e, None, :]
            psi = psi.reshape(e - s, 1 << q) @ Us[t].T
        acc = (np.abs(psi) ** 2)[:, bits(q)[:, 0] == 1].sum(1)
        out[s:e] = acc
    return out


def haar_unitary(q, rng):
    k = 1 << q
    g = rng.standard_normal((k, k)) + 1j * rng.standard_normal((k, k))
    Q, R = np.linalg.qr(g)
    d = np.diag(R)
    return Q * (d / np.abs(d))[None, :]


def forrelation_circuit(Fsgn, Gsgn, n):
    """Hadamard-test circuit: data <- H^n|0> = |u>; ancilla <- H|0>;
    controlled on ancilla=1: phase g, H^n, phase f; then H on ancilla; accept iff ancilla = 0.
    Query count T = 2 (one to g, one to f).  Fsgn, Gsgn: (B, 2^n) +-1 tables. Returns p (B,)."""
    B, k = Fsgn.shape
    Hn = hadamard_matrix(n).astype(np.complex128) / math.sqrt(k)
    u = np.full(k, 1.0 / math.sqrt(k))
    psi = np.empty((B, 2, k), dtype=np.complex128)
    psi[:, 0, :] = u / math.sqrt(2)
    psi[:, 1, :] = u / math.sqrt(2)
    psi[:, 1, :] *= Gsgn                                   # controlled query of g
    psi[:, 1, :] = psi[:, 1, :] @ Hn.T                      # controlled H^n
    psi[:, 1, :] *= Fsgn                                   # controlled query of f
    a0 = (psi[:, 0, :] + psi[:, 1, :]) / math.sqrt(2)       # H on ancilla
    return (np.abs(a0) ** 2).sum(1)


def forrelation_closed(Fsgn, Gsgn, n):
    k = 1 << n
    H = hadamard_matrix(n).astype(np.float64)
    phi = np.einsum('bi,ij,bj->b', Fsgn.astype(np.float64), H, Gsgn.astype(np.float64)) / (k * math.sqrt(k))
    return (1 + phi) / 2, phi


def grover_tables(Xbits, n, maxJ, init=None):
    """Grover search with BBHT iteration schedule.  Xbits: (B, N) 0/1.  init: initial state |s>
    (default uniform).  Returns p_j (B, maxJ+1): probability that measuring the address after j
    iterations yields i with x_i = 1 (the verification query is charged, so j iterations cost j+1)."""
    B, N = Xbits.shape
    assert N == 1 << n
    if init is None:
        s = np.full(N, 1.0 / math.sqrt(N))
    else:
        s = init
    D = 2.0 * np.outer(s, s) - np.eye(N)                    # diffusion about |s>
    psi = np.tile(s, (B, 1))
    Xf = Xbits.astype(np.float64)
    out = np.empty((B, maxJ + 1))
    Xs = 1.0 - 2.0 * Xf
    for j in range(maxJ + 1):
        out[:, j] = ((np.abs(psi) ** 2) * Xf).sum(1)
        psi = (psi * Xs) @ D.T                              # oracle then diffusion
    return out


def grover_closed(w, N, maxJ):
    """sin^2((2j+1) theta_w), theta_w = arcsin sqrt(w/N)."""
    w = np.asarray(w, dtype=np.float64)
    th = np.arcsin(np.sqrt(w / N))
    return np.sin((2 * np.arange(maxJ + 1)[:, None] + 1) * th[None, :]) ** 2   # (maxJ+1, len(w))


# ----------------------------------------------------------------------------------------------
# Canonical AA simulator (AA14 Thm 3.3 proof; Turturean Sec 1.3): greedy decision tree
# ----------------------------------------------------------------------------------------------
def subcube_idx(free, base):
    if len(free) == 0:
        return np.array([base], dtype=np.int64)
    return base + bits(len(free)) @ (1 << np.asarray(free, dtype=np.int64))


def aa_tree(p, N, eps, delta, rule="max", d=None, order=None, max_nodes=200000):
    """Build the decision tree exactly.

    At a node (restriction rho): if Var(p_rho) <= v0 = eps^2 delta/2 -> leaf, output E[p_rho].
    Otherwise query one free variable with Inf >= w0 = C_TT * v0^{5/2} / d^6  (guaranteed to exist
    by Turturean Thm 1.1; d = degree bound, default: actual degree of p at the root, capped by 2T).
    rule: 'max'      -> largest influence, ties -> smallest index
          'maxord'   -> largest influence, ties -> first in the fixed order `order`
          'first'    -> smallest index with Inf >= w0
    Returns dict with nodes, leaves and summary statistics."""
    v0 = eps * eps * delta / 2.0
    M = 1 << N
    if d is None:
        ph = walsh(p)
        wdeg = bits(N).sum(1)
        nz = np.abs(ph) > 1e-12
        d = int(wdeg[nz].max()) if nz.any() else 1
    w0 = C_TT * v0 ** 2.5 / d ** 6
    nodes, leaves = [], []

    def rec(fixed):
        fv = [i for i, _ in fixed]
        base = 0
        for var, val in fixed:
            base |= val << var
        free = [i for i in range(N) if i not in fv]
        k = len(free)
        sub = p[subcube_idx(free, base)]
        ph = walsh(sub)
        mean = float(ph[0])
        var = max(float((ph ** 2).sum() - mean ** 2), 0.0)
        nid = len(nodes)
        node = dict(id=nid, fixed=tuple(fixed), free=tuple(free), mean=mean, var=var,
                    chosen=None, children=None, infmax=None, infmin=None, depth=len(fixed))
        nodes.append(node)
        if k == 0 or var <= v0:
            leaves.append(nid)
            return nid
        # position bit a of the sub-cube index <-> free[a]; sum of phat(S)^2 over S containing free[a]
        bk = bits(k)
        inf = np.array([((ph ** 2) * (bk[:, a] == 1)).sum() for a in range(k)])
        node["infmax"] = float(inf.max())
        node["infmin"] = float(inf.min())
        if rule == "max":
            a = int(np.argmax(inf))
        elif rule == "maxord":
            seq = [a for a in range(k) if abs(inf[a] - inf.max()) <= 1e-12 * max(1.0, inf.max())]
            pos = {free[a]: i for i, a in enumerate(seq)}
            a = min(seq, key=lambda a: order[free[a]])
        elif rule == "first":
            a = int(np.argmax(inf >= w0))
        else:
            raise ValueError(rule)
        node["chosen"] = free[a]
        node["inf_chosen"] = float(inf[a])
        c0 = rec(fixed + [(free[a], 0)])
        c1 = rec(fixed + [(free[a], 1)])
        node["children"] = (c0, c1)
        return nid

    root = rec([])
    if len(nodes) > max_nodes:
        raise RuntimeError("tree too large")

    S = np.empty(M)
    V = np.empty(M)
    L = np.empty(M, dtype=np.int64)

    def fill(nid):
        node = nodes[nid]
        fv = [i for i, _ in node["fixed"]]
        base = 0
        for var, val in node["fixed"]:
            base |= val << var
        if node["children"] is None:
            idx = subcube_idx(node["free"], base)
            S[idx] = node["mean"]
            V[idx] = node["var"]
            L[idx] = nid
            return
        fill(node["children"][0])
        fill(node["children"][1])

    fill(root)
    internal = [n for n in nodes if n["children"] is not None]
    summary = dict(
        N=N, eps=eps, delta=delta, v0=v0, d=d, w0=w0,
        n_nodes=len(nodes), n_leaves=len(leaves), n_internal=len(internal),
        max_depth=max(n["depth"] for n in nodes),
        max_depth_leaf=max(nodes[l]["depth"] for l in leaves),
        min_depth_leaf=min(nodes[l]["depth"] for l in leaves),
        mean_depth_leaf=float(np.mean([nodes[l]["depth"] for l in leaves])),
        min_infmax_over_w0=float(min(n["infmax"] for n in internal) / w0) if internal else None,
        min_infchosen_over_w0=float(min(n["inf_chosen"] for n in internal) / w0) if internal else None,
        min_infmax_over_w0_naive=float(min(n["infmax"] for n in internal) / w0) if internal else None,
        var_root=float(nodes[0]["var"]),
        mean_root=float(nodes[0]["mean"]),
    )
    return dict(S=S, leafvar=V, leafid=L, nodes=nodes, leaves=leaves, summary=summary)


# ----------------------------------------------------------------------------------------------
# Structure statistics of a bad set
# ----------------------------------------------------------------------------------------------
def frontier_from_order(B, order):
    """B: bool (M,).  Flag inputs in the given order.  Returns (flag_rate, fn_rate) at every distinct
    prefix boundary of the ordering (valid thresholds)."""
    Bs = B[order].astype(np.float64)
    M = len(B)
    nb = Bs.sum()
    if nb == 0:
        return np.array([0.0]), np.array([0.0])
    cum = np.cumsum(Bs)
    t = np.arange(1, M + 1)
    return t / M, (nb - cum) / nb


def frontier_threshold(feature, B, high_first=True):
    f = feature if high_first else -feature
    order = np.argsort(-f, kind="stable")
    fr, fn = frontier_from_order(B, order)
    fs = f[order]
    keep = np.r_[fs[1:] != fs[:-1], True]
    return fr[keep], fn[keep]


def frontier_cells(cell, B):
    """Flag whole cells in decreasing bad-density order."""
    cell = np.asarray(cell)
    nc = cell.max() + 1
    size = np.bincount(cell, minlength=nc).astype(np.float64)
    nb = np.bincount(cell, weights=B.astype(np.float64), minlength=nc)
    dens = np.where(size > 0, nb / np.maximum(size, 1), -1.0)
    o = np.argsort(-dens, kind="stable")
    M = len(B)
    tot = nb.sum()
    flag = np.cumsum(size[o]) / M
    fn = (tot - np.cumsum(nb[o])) / tot if tot > 0 else np.zeros(len(o))
    keep = np.r_[dens[o][1:] != dens[o][:-1], True]
    return flag[keep], fn[keep]


def fn_at(fr, fn, rho):
    """Smallest FN rate achievable with flag rate <= rho (frontier is monotone in flag)."""
    ok = fr <= rho + 1e-15
    if not ok.any():
        return None
    return float(fn[ok][-1])


def xor_autocorr(B):
    M = len(B)
    bh = walsh(B.astype(np.float64))
    C = (M * M) * walsh(bh ** 2)
    return np.rint(C).astype(np.int64)


def perm_image(Bset_ints, perm, N):
    out = np.zeros(len(Bset_ints), dtype=np.int64)
    for i in range(N):
        out += ((Bset_ints >> i) & 1) << perm[i]
    return out


def signature_classes(B, N):
    """Necessary condition for a coordinate permutation to stabilise B: the multiset
    {|Bhat({i,j})| : j != i} together with Bhat({i}) must agree.  Returns partition of [N]."""
    bh = walsh(B.astype(np.float64))
    bt = bits(N)
    deg = bt.sum(1)
    sig = []
    for i in range(N):
        single = bh[(deg == 1) & (bt[:, i] == 1)][0]
        pairs = np.sort(np.abs(bh[(deg == 2) & (bt[:, i] == 1)]))
        sig.append((round(float(single), 9), tuple(np.round(pairs, 9))))
    uniq = {}
    cls = []
    for i, s in enumerate(sig):
        if s not in uniq:
            uniq[s] = len(uniq)
        cls.append(uniq[s])
    return cls


def lowdeg_fourier(B, N, maxdeg=4):
    M = len(B)
    bh = walsh(B.astype(np.float64))
    nb = int(B.sum())
    deg = bits(N).sum(1)
    out = []
    base = nb * (M - nb) / ((M - 1) * M * M) if 0 < nb < M else float('nan')
    for dd in range(1, maxdeg + 1):
        msk = deg == dd
        c2 = bh[msk] ** 2
        out.append(dict(degree=dd, n_sets=int(msk.sum()), mass=float(c2.sum()),
                        mass_per_set=float(c2.mean()), baseline_per_set=base,
                        ratio=float(c2.mean() / base) if base else float('nan'),
                        max_coef=float(np.sqrt(c2.max())) if msk.any() else 0.0,
                        max_over_baseline=float(np.sqrt(c2.max() / base)) if base else float('nan')))
    return out, bh


def qbit_cover(B, N, q, n_random=0, rng=None):
    M = 1 << N
    bt = bits(N)
    res = []
    for Q in itertools.combinations(range(N), q):
        cid = bt[:, list(Q)] @ (1 << np.arange(q, dtype=np.int64))
        nbc = np.bincount(cid, weights=B.astype(np.float64), minlength=1 << q)
        res.append(((nbc > 0).sum() / (1 << q), Q))
    res.sort()
    best_flag, bestQ = res[0]
    cid = bt[:, list(bestQ)] @ (1 << np.arange(q, dtype=np.int64))
    fr, fn = frontier_cells(cid, B)
    rnd = []
    if n_random:
        nb = int(B.sum())
        for _ in range(n_random):
            R = np.zeros(M, dtype=bool)
            R[rng.choice(M, nb, replace=False)] = True
            bf = 1.0
            for Q in itertools.combinations(range(N), q):
                c2 = bt[:, list(Q)] @ (1 << np.arange(q, dtype=np.int64))
                nbc = np.bincount(c2, weights=R.astype(np.float64), minlength=1 << q)
                bf = min(bf, (nbc > 0).sum() / (1 << q))
            rnd.append(bf)
    return dict(q=q, best_flag_rate=float(best_flag), best_coords=[int(i) for i in bestQ],
                frontier=dict(flag=fr.tolist(), fn=fn.tolist()),
                n_coord_subsets=len(res), random_baseline_min_flag=rnd,
                random_baseline_median=float(np.median(rnd)) if rnd else None)


def analyze_bad_set(p, S, B, N, tree, name, with_cover=(1, 2, 3), n_random_cover=40, rng=None,
                    exhaustive_perm_limit=8, n_random_perm=2000):
    M = 1 << N
    bt = bits(N)
    nb = int(B.sum())
    res = dict(name=name, N=N, n_bad=nb, density=nb / M)
    # theorem budget
    # leaves
    nodes = tree["nodes"]
    L = tree["leafid"]
    leaf_sizes = np.bincount(L)
    leaf_bad = np.bincount(L, weights=B.astype(np.float64))
    leaves = tree["leaves"]
    res["leaf_depth_hist"] = np.bincount([nodes[l]["depth"] for l in leaves]).tolist()
    res["bad_per_leaf"] = sorted(
        [dict(depth=nodes[l]["depth"], size=int(leaf_sizes[l]), bad=int(round(leaf_bad[l])),
              frac_bad=float(leaf_bad[l] / leaf_sizes[l]), mean=nodes[l]["mean"], var=nodes[l]["var"])
         for l in leaves if leaf_bad[l] > 0], key=lambda d: -d["bad"])[:40]
    res["n_leaves_with_bad"] = int(sum(1 for l in leaves if leaf_bad[l] > 0))
    res["n_leaves"] = len(leaves)
    # Hamming weight structure
    w = bt.sum(1)
    res["bad_weight_hist"] = np.bincount(w[B], minlength=N + 1).tolist()
    res["all_weight_hist_frac"] = (np.bincount(w, minlength=N + 1) / M).tolist()
    # XOR translations
    C = xor_autocorr(B) if nb > 0 else np.zeros(M, dtype=np.int64)
    res["xor_translation_stabilizer_size"] = int((C == nb).sum()) if nb > 0 else None
    res["xor_autocorr_max_nonzero_shift_over_nb"] = float(C[1:].max() / nb) if nb > 0 and N > 0 else None
    res["xor_stabilizer_elements"] = [int(r) for r in np.nonzero(C == nb)[0][:20]] if nb > 0 else None
    # coordinate permutations
    cls = signature_classes(B, N) if 0 < nb < M else None
    if cls is not None:
        sizes = np.bincount(cls)
        res["signature_class_sizes"] = sorted(sizes.tolist(), reverse=True)
        res["signature_trivial_stabilizer"] = bool(len(sizes) == N)
    Bset = np.nonzero(B)[0].astype(np.int64)
    if nb > 0 and N <= exhaustive_perm_limit:
        cnt = 0
        for perm in itertools.permutations(range(N)):
            if np.array_equal(np.sort(perm_image(Bset, perm, N)), Bset):
                cnt += 1
        res["permutation_stabilizer_size_exact"] = cnt
    elif nb > 0:
        cnt = 0
        for i in range(N):
            for j in range(i + 1, N):
                perm = list(range(N)); perm[i], perm[j] = perm[j], perm[i]
                if np.array_equal(np.sort(perm_image(Bset, perm, N)), Bset):
                    cnt += 1
        res["transpositions_preserving_B"] = cnt
        cnt = 0
        for _ in range(n_random_perm):
            perm = rng.permutation(N)
            if np.array_equal(np.sort(perm_image(Bset, perm, N)), Bset):
                cnt += 1
        res["random_permutations_tested"] = n_random_perm
        res["random_permutations_preserving_B"] = cnt
    # low-degree Fourier
    ld, bh = lowdeg_fourier(B, N)
    res["low_degree_fourier"] = ld
    # Monte-Carlo calibration of the degree-1/2/3 mass and max coefficient
    if 0 < nb < M:
        deg = bt.sum(1)
        stats = {dd: [] for dd in (1, 2, 3)}
        mxs = {dd: [] for dd in (1, 2, 3)}
        stab = []
        for _ in range(200):
            R = np.zeros(M, dtype=bool)
            R[rng.choice(M, nb, replace=False)] = True
            rh = walsh(R.astype(np.float64))
            for dd in (1, 2, 3):
                c2 = rh[deg == dd] ** 2
                stats[dd].append(c2.sum())
                mxs[dd].append(np.sqrt(c2.max()))
            Cr = xor_autocorr(R)
            stab.append(int((Cr == nb).sum()))
        res["mc_random_sets"] = 200
        res["fourier_mass_percentile"] = {str(dd): float(np.mean(np.array(stats[dd]) <= ld[dd - 1]["mass"])) for dd in (1, 2, 3)}
        res["fourier_max_percentile"] = {str(dd): float(np.mean(np.array(mxs[dd]) <= ld[dd - 1]["max_coef"])) for dd in (1, 2, 3)}
        res["random_set_xor_stabilizer_sizes"] = sorted(set(stab))
    # predictors
    pred = {}
    if nb > 0:
        fr, fn = frontier_threshold(w, B, high_first=True)
        fr2, fn2 = frontier_cells(w, B)
        pred["hamming_weight_cell"] = {f"fn@flag<={r}": fn_at(fr2, fn2, r) for r in (2 * nb / M, 10 * nb / M, 0.1, 0.5, 1.0)}
        fr3, fn3 = frontier_cells(L, B)
        pred["aa_leaf_identity_free"] = {f"fn@flag<={r}": fn_at(fr3, fn3, r) for r in (2 * nb / M, 10 * nb / M, 0.1, 0.5, 1.0)}
        frv, fnv = frontier_threshold(tree["leafvar"], B, high_first=True)
        pred["aa_leaf_variance_high_first"] = {f"fn@flag<={r}": fn_at(frv, fnv, r) for r in (2 * nb / M, 10 * nb / M, 0.1, 0.5, 1.0)}
        frv2, fnv2 = frontier_threshold(tree["leafvar"], B, high_first=False)
        pred["aa_leaf_variance_low_first"] = {f"fn@flag<={r}": fn_at(frv2, fnv2, r) for r in (2 * nb / M, 10 * nb / M, 0.1, 0.5, 1.0)}
        best_single = None
        for i in range(N):
            for val in (0, 1):
                flag = bt[:, i] == val
                fl = flag.mean()
                f_ = 1.0 - (B & flag).sum() / nb
                if best_single is None or (f_, fl) < (best_single["fn"], best_single["flag"]):
                    best_single = dict(bit=i, value=val, fn=float(f_), flag=float(fl))
        pred["best_single_bit"] = best_single
        pred["covers"] = []
        for q in with_cover:
            pred["covers"].append(qbit_cover(B, N, q, n_random=n_random_cover if q <= 3 else 5, rng=rng))
        res["predictors"] = pred
    return res, bh
