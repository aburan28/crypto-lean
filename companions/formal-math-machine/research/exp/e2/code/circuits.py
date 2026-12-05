"""Circuit families for experiment e2 (all in the primitive Clifford+T gate set of cliffordt.py).

Gates are (name, (qubits...)) in TIME order.  Qubit 0 is the most significant bit.

Families
  random_clifford_t(n, depth, seed, geometry) : depth layers; each layer puts a random 1-qubit gate
        from {H,S,Sdg,T,Tdg,X,Z} on every qubit, then a random perfect matching with CNOT/CZ
        (geometry 'all' = any pair, '1d' = nearest neighbours on a line).
  qft_ct(n, eps, inverse) : textbook QFT (H, controlled-R_l, swaps).  controlled-R_1 = CZ,
        controlled-R_2 = CS (3 T's exactly); for l >= 3 the controlled phase is written as
        CR_l = e^{i theta/4} (Rz(theta/2) on ctrl)(Rz(theta/2) on tgt) CNOT (Rz(-theta/2) on tgt) CNOT
        with theta = 2 pi / 2^l, and every Rz is synthesised in Clifford+T to operator-norm error <= eps
        by the Ross-Selinger gridsynth algorithm (pygridsynth).  The global phase e^{i theta/4} is
        dropped (recorded as a float).
  shor_ct(N, a, eps) : Vedral-Barenco-Ekert (quant-ph/9511018, Figs 2-6) modular exponentiation
        |x,1> -> |x, a^x mod N> with 2n exponent qubits, n-bit registers, ripple adders, Toffoli
        based (each Toffoli = 7 T, 6 CNOT, 2 H), followed by the inverse QFT on the exponent register.
        n = bitlength(N).  Total qubits 7n + 1 (VBE's naive 7n+1 layout).
"""
import random
import mpmath as mp
from functools import lru_cache
from toffoli_7t import toffoli as _toffoli_decomposed

_DECOMPOSE = {"v": True}


def toffoli(a, b, c):
    """Toffoli gate: Clifford+T decomposition (default) or a single classical 'TOFF' gate."""
    if _DECOMPOSE["v"]:
        return _toffoli_decomposed(a, b, c)
    return [("TOFF", (a, b, c))]


def simulate_classical(gates, bits):
    """Simulate a classical reversible circuit (X, CNOT, TOFF, SWAP) on a bit list (in place)."""
    for name, qs in gates:
        if name == "X":
            bits[qs[0]] ^= 1
        elif name == "CNOT":
            bits[qs[1]] ^= bits[qs[0]]
        elif name == "TOFF":
            bits[qs[2]] ^= bits[qs[0]] & bits[qs[1]]
        elif name == "SWAP":
            bits[qs[0]], bits[qs[1]] = bits[qs[1]], bits[qs[0]]
        else:
            raise ValueError(name)
    return bits

ONE_Q = ("H", "S", "Sdg", "T", "Tdg", "X", "Z")


def random_clifford_t(n, depth, seed, geometry="all", p_twoq=0.5):
    rng = random.Random(seed)
    gates = []
    for _ in range(depth):
        for q in range(n):
            gates.append((rng.choice(ONE_Q), (q,)))
        qs = list(range(n))
        rng.shuffle(qs)
        if geometry == "1d":
            start = rng.choice([0, 1])
            pairs = [(i, i + 1) for i in range(start, n - 1, 2)]   # nearest neighbours on the line
        else:
            pairs = [(qs[i], qs[i + 1]) for i in range(0, n - 1, 2)]
        for (u, v) in pairs:
            if rng.random() < p_twoq:
                gates.append(("CNOT", (u, v) if rng.random() < 0.5 else (v, u)))
            else:
                gates.append(("CZ", (u, v)))
    return gates


# ----------------------------------------------------------------------------- gridsynth
_SYNTH_CACHE = {}


def rz_ct(angle_pi_over_2l, l, sign, eps, seed=1):
    """Clifford+T circuit approximating Rz(sign*pi/2^l) to operator-norm error <= eps UP TO A
    GLOBAL PHASE (Ross-Selinger gridsynth, pygridsynth).  Returns (gates, err, dropped_phase):
    gates is a list of 1-qubit gates on qubit 0 in time order; dropped_phase is the product of the
    W = e^{i pi/4} global-phase gates emitted by gridsynth, so that
        dropped_phase * (product of gates) approximates Rz(theta) with ||.|| <= err."""
    key = (l, sign, eps, seed)
    if key in _SYNTH_CACHE:
        return _SYNTH_CACHE[key]
    import numpy as np
    from pygridsynth import gridsynth_gates
    mp.mp.dps = 80
    theta = sign * mp.pi / 2 ** l
    g = gridsynth_gates(theta=mp.nstr(theta, 60), epsilon=mp.mpf(eps), seed=seed)
    gates = []
    nW = 0
    for ch in g:
        if ch == "W":
            nW += 1          # global phase e^{i pi/4}; dropped and recorded
            continue
        assert ch in ("H", "T", "S", "X"), ch
        gates.append((ch, (0,)))
    Hm = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    Tm = np.diag([1, np.exp(1j * np.pi / 4)])
    Sm = np.diag([1, 1j])
    Xm = np.array([[0, 1], [1, 0]])
    M = np.eye(2, dtype=complex)
    for name, _ in gates:
        M = {"H": Hm, "T": Tm, "S": Sm, "X": Xm}[name] @ M
    th = float(theta)
    R = np.diag([np.exp(-1j * th / 2), np.exp(1j * th / 2)])
    dropped = complex(np.exp(1j * np.pi / 4)) ** nW
    err = float(np.linalg.norm(dropped * M - R, 2))      # gridsynth approximates Rz on the nose
    assert err <= eps * (1 + 1e-6), (err, eps)
    _SYNTH_CACHE[key] = (gates, err, dropped)
    return gates, err, dropped


def controlled_phase_ct(c, t, l, eps, conj=False):
    """Controlled R_l = diag(1,1,1,e^{+-2 pi i/2^l}) on control c, target t  (conj=True -> inverse).
    Returns (gates, dropped_phase, list_of_rz_errors) with
        dropped_phase * (product of gates)  =  CR_l^{+-1}  up to the listed errors.
    l = 1: CZ (exact).  l = 2: CS = T(c) T(t) CNOT T(t)^-1 CNOT (exact, 3 T's, phase 1).
    l >= 3: CR_l = e^{i th/4} (Rz(th/2) on c)(Rz(th/2) on t) CNOT (Rz(-th/2) on t) CNOT, th = 2 pi/2^l,
            each Rz synthesised by gridsynth (its own dropped phase is folded into dropped_phase)."""
    import cmath
    if l == 1:
        return ([("CZ", (c, t))], 1.0 + 0j, [])
    sgn = -1 if conj else 1
    theta = 2 * cmath.pi / 2 ** l
    if l == 2:
        g1, g2 = ("T", "Tdg") if not conj else ("Tdg", "T")
        gates = [("CNOT", (c, t)), (g2, (t,)), ("CNOT", (c, t)), (g1, (t,)), (g1, (c,))]
        return (gates, 1.0 + 0j, [])
    s_fwd = 1 if not conj else -1
    gp, e1, php = rz_ct(None, l, s_fwd, eps)
    gm, e2, phm = rz_ct(None, l, -s_fwd, eps)
    gates = [("CNOT", (c, t))] + [(g, (t,)) for g, _ in gm] + [("CNOT", (c, t))] \
        + [(g, (t,)) for g, _ in gp] + [(g, (c,)) for g, _ in gp]
    phase = cmath.exp(sgn * 1j * theta / 4) * php ** 2 * phm
    return (gates, phase, [e2, e1, e1])


def qft_ct(n, eps, inverse=False):
    """Textbook QFT on qubits 0..n-1 (qubit 0 = most significant).  Returns (gates, info)."""
    gates = []
    phase = 1.0 + 0j
    errs = []
    body = []
    for j in range(n):
        body.append(("H", (j,)))
        for k in range(j + 1, n):
            body.append(("CR", (k, j, k - j + 1)))
    for i in range(n // 2):
        body.append(("SWAP", (i, n - 1 - i)))
    if inverse:
        body = body[::-1]
    for name, qs in body:
        if name == "H":
            gates.append(("H", qs))
        elif name == "SWAP":
            gates.append(("SWAP", qs))
        else:
            c, t, l = qs
            g, ph, es = controlled_phase_ct(c, t, l, eps, conj=inverse)
            gates += g
            phase *= ph
            errs += es
    info = {"global_phase_dropped": phase, "sum_rz_err": float(sum(errs)), "n_rz": len(errs)}
    return gates, info


# ----------------------------------------------------------------------------- VBE arithmetic
def swap_regs(a, b):
    g = []
    for x, y in zip(a, b):
        g += [("CNOT", (x, y)), ("CNOT", (y, x)), ("CNOT", (x, y))]
    return g


def plain_add(A, B, C):
    """VBE plain adder: B <- A + B (B has one more bit than A; C = n-1 zeroed carry qubits).
    A unchanged, C restored to 0.  All gates self-inverse."""
    n = len(A)
    g = []
    for i in range(n):
        if i < n - 1:
            if i > 0:
                g += [("CNOT", (C[i - 1], A[i])), ("CNOT", (C[i - 1], B[i]))]
            g += toffoli(A[i], B[i], C[i])
            if i > 0:
                g += [("CNOT", (C[i - 1], C[i]))]
        else:
            g += [("CNOT", (C[n - 2], A[i])), ("CNOT", (C[n - 2], B[i]))]
            g += toffoli(A[i], B[i], B[n])
            g += [("CNOT", (C[n - 2], B[n]))]
    for i in range(n - 1, -1, -1):
        if i < n - 1:
            g += toffoli(A[i], B[i], C[i])
            g += [("CNOT", (A[i], B[i])), ("CNOT", (C[i], B[i])), ("CNOT", (C[i], A[i]))]
            if i > 0:
                g += [("CNOT", (C[i - 1], C[i]))]
        else:
            g += [("CNOT", (A[i], B[i])), ("CNOT", (C[n - 2], B[i])), ("CNOT", (C[n - 2], A[i]))]
    return g


def set_bits(x, n):
    """Positions i in 0..n-1 where x has a 1.  Arithmetic registers (A, B, T, Nreg, C) are
    LSB-first: register value = sum_i R_i 2^i, so bit i of x lives on qubit base+i."""
    return [i for i in range(n) if (x >> i) & 1]


def mod_add(A, B, Nreg, C, f, N):
    """VBE adder mod N (Fig. 4): B <- (A + B) mod N.  Precondition: B's top bit 0, A < N, B < N,
    Nreg = N, C = 0, f = 0.  All restored except B."""
    n = len(A)
    g = []
    add = plain_add(A, B, C)
    g += add                                           # 1. B = a + b
    g += swap_regs(A, Nreg)                            # 2. A = N, Nreg = a
    g += add[::-1]                                     # 3. B = a + b - N ; B[n] = [a+b<N]
    g += [("CNOT", (B[n], f))]                         # 4. f = overflow
    for i in set_bits(N, n):                           # 5. A = N * f
        g += [("X", (A[i],)), ("CNOT", (f, A[i]))]
    g += add                                           # 6. B = (a+b) mod N
    g += swap_regs(A, Nreg)                            # 7. A = a, Nreg = N*f
    g += add[::-1]                                     # 8. B = (a+b mod N) - a ; B[n] = NOT f
    for i in set_bits(N, n):                           # 9. Nreg = N   (Nreg_i = f, so xor with NOT f gives 1)
        g += [("CNOT", (B[n], Nreg[i]))]
    g += [("X", (B[n],)), ("CNOT", (B[n], f)), ("X", (B[n],))]   # 10. f = f xor f = 0
    g += add                                           # 11. B = a + b mod N ; B[n] = (NOT f) xor carry = 0
    return g


def controlled_mult(ctrl, X, B, T, Nreg, C, f, N, mult):
    """VBE controlled multiplier (Fig. 5): |x, 0> -> |x, ctrl ? (mult*x mod N) : x>.
    X: n bits (unchanged), B: n+1 bits (result in low n bits), T: n zeroed bits.  mult < N."""
    n = len(X)
    g = []
    for j in range(n):
        d = (mult * (1 << j)) % N
        load = [tg for k in set_bits(d, n) for tg in toffoli(ctrl, X[j], T[k])]
        g += load
        g += mod_add(T, B, Nreg, C, f, N)
        g += load
    for j in range(n):                                  # conditional copy when ctrl = 0
        g += [("X", (ctrl,))] + toffoli(ctrl, X[j], B[j]) + [("X", (ctrl,))]
    return g


def shor_ct(N, a, eps, decompose=True, with_qft=True):
    """Period-finding circuit for N (n bits, semiprime or prime power), base a coprime to N:
    |0>_{2n} |0>_A |0>_B |0>_T |0>_Nreg |0>_C |0>_f  ->  QFT^{-1} (H^{⊗2n}; a^x mod N).
    Qubit layout (7n+1 qubits): X[0..2n-1] exponent (MSB first, qubit 0 = most significant),
    A[0..n-1] accumulator, B[0..n] (n+1 bits), T[0..n-1], Nreg[0..n-1], C[0..n-2], f -- the
    arithmetic registers are LSB-first (index 0 = least significant bit)."""
    _DECOMPOSE["v"] = decompose
    n = N.bit_length()
    m = 2 * n
    X = list(range(0, m))
    A = list(range(m, m + n))
    B = list(range(m + n, m + 2 * n + 1))
    T = list(range(m + 2 * n + 1, m + 3 * n + 1))
    Nreg = list(range(m + 3 * n + 1, m + 4 * n + 1))
    C = list(range(m + 4 * n + 1, m + 5 * n))
    f = m + 5 * n
    assert f + 1 == 7 * n + 1
    gates = []
    gates += [("X", (Nreg[i],)) for i in set_bits(N, n)]
    gates += [("X", (A[0],))]                               # A <- 1  (LSB-first)
    gates += [("H", (q,)) for q in X]
    ainv = pow(a, -1, N)
    for i in range(m):                                      # X[i] controls the bit 2^{m-1-i}
        e = 1 << (m - 1 - i)
        c_fwd = pow(a, e, N)
        c_inv = pow(ainv, e, N)
        gates += controlled_mult(X[i], A, B, T, Nreg, C, f, N, c_fwd)
        gates += swap_regs(A, B[:n])
        gates += controlled_mult(X[i], A, B, T, Nreg, C, f, N, c_inv)[::-1]
    modexp_gates = list(gates)
    info = {}
    if with_qft:
        qg, info = qft_ct(m, eps, inverse=True)
        gates += qg
    _DECOMPOSE["v"] = True
    layout = {"X": X, "A": A, "B": B, "T": T, "Nreg": Nreg, "C": C, "f": f, "n": n, "m": m,
              "n_qubits": 7 * n + 1, "N": N, "a": a, "modexp_G": len(modexp_gates),
              "modexp_gates": modexp_gates}
    return gates, layout, info


def shor_ideal_amplitude(N, a, y_X, a_res):
    """Independent classical evaluation of the ideal (un-synthesised) circuit's amplitude
    <y_X, a_res, 0..0, N, 0, 0| QFT^{-1} U |0>.  Returns complex amplitude (ideal circuit,
    without the global phase that the Clifford+T version drops)."""
    import cmath
    n = N.bit_length()
    m = 2 * n
    tot = 0j
    x = 1
    # a^x mod N for x = 0..2^m-1 is periodic with period r <= N ; iterate the period only
    r = 1
    v = a % N
    while v != 1:
        v = (v * a) % N
        r += 1
    # residues over one period
    res = []
    v = 1
    for _ in range(r):
        res.append(v)
        v = (v * a) % N
    M = 1 << m
    for k in range(M // r + 1):
        for x0 in range(r):
            x = k * r + x0
            if x >= M:
                break
            if res[x0] == a_res:
                tot += cmath.exp(-2j * cmath.pi * ((x * y_X) % M) / M)
    return tot / M


def circuit_stats(gates):
    from collections import Counter
    c = Counter(g[0] for g in gates)
    return {"G": len(gates), **dict(sorted(c.items()))}
