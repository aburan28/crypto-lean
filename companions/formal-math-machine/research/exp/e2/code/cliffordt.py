"""Exact Clifford+T arithmetic and gate phase tables for experiment e2.

Amplitude encoding (Meichanetzidis et al., arXiv:2611.41566, Lem. 3, d = 3):
every gate tensor entry equals  gamma_g * zeta^j  with  zeta = exp(2*pi*i/8), j in Z_8,
gamma_g = 1/sqrt(2) for H and 1 otherwise.  Hence

    <y|U|x> = (prod_g gamma_g) * (global phase) * sum_{r=0}^{7} zeta^r * N_r,

where N_r = #{path assignments with sum_g j_g = r mod 8} is the number of satisfying
assignments of one of eight 3-CNF formulas built from the circuit (see encode.py).

This file provides:
  * ZW  : exact elements of the ring Z[zeta_8, 1/2] as (c0,c1,c2,c3)/2^k.
  * float matrices of the primitive gates,
  * PHASE[gatename] : for each gate, a table mapping the tuple of input index values
    (one 0/1 per input wire, in the order the gate lists its qubits) to a dict
    {output tuple : j}, only for nonzero entries; plus GAMMA[gatename].
All primitive gates act on <= 2 qubits.
"""
from fractions import Fraction
import numpy as np
import cmath

ZETA = cmath.exp(2j * np.pi / 8)  # zeta_8


class ZW:
    """Exact element (c0 + c1*z + c2*z^2 + c3*z^3) / 2^k of Z[zeta_8, 1/2], z^4 = -1."""
    __slots__ = ("c", "k")

    def __init__(self, c, k=0):
        c = tuple(int(x) for x in c)
        assert len(c) == 4
        # normalise: pull out common factors of 2 from all coefficients
        while k > 0 and all(x % 2 == 0 for x in c):
            c = tuple(x // 2 for x in c)
            k -= 1
        self.c = c
        self.k = k

    @staticmethod
    def zero():
        return ZW((0, 0, 0, 0), 0)

    @staticmethod
    def one():
        return ZW((1, 0, 0, 0), 0)

    @staticmethod
    def from_int(a):
        return ZW((a, 0, 0, 0), 0)

    @staticmethod
    def zeta_power(j):
        j %= 8
        if j == 0:
            return ZW((1, 0, 0, 0), 0)
        if j == 4:
            return ZW((-1, 0, 0, 0), 0)
        c = [0, 0, 0, 0]
        c[j % 4] = 1 if j < 4 else -1
        return ZW(tuple(c), 0)

    @staticmethod
    def inv_sqrt2():
        # 1/sqrt(2) = (z - z^3)/2
        return ZW((0, 1, 0, -1), 1)

    def _align(self, other):
        if self.k == other.k:
            return self.c, other.c, self.k
        if self.k < other.k:
            f = 2 ** (other.k - self.k)
            return tuple(x * f for x in self.c), other.c, other.k
        f = 2 ** (self.k - other.k)
        return self.c, tuple(x * f for x in other.c), self.k

    def __add__(self, o):
        a, b, k = self._align(o)
        return ZW(tuple(x + y for x, y in zip(a, b)), k)

    def __sub__(self, o):
        a, b, k = self._align(o)
        return ZW(tuple(x - y for x, y in zip(a, b)), k)

    def __neg__(self):
        return ZW(tuple(-x for x in self.c), self.k)

    def __mul__(self, o):
        a, b = self.c, o.c
        c0 = a[0] * b[0] - a[1] * b[3] - a[2] * b[2] - a[3] * b[1]
        c1 = a[0] * b[1] + a[1] * b[0] - a[2] * b[3] - a[3] * b[2]
        c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0] - a[3] * b[3]
        c3 = a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0]
        return ZW((c0, c1, c2, c3), self.k + o.k)

    def __eq__(self, o):
        a, b, _ = self._align(o)
        return a == b

    def __hash__(self):
        a, _, k = self._align(ZW.zero())
        return hash((a, k))

    def value(self):
        z = complex(ZETA)
        return sum(c * z ** i for i, c in enumerate(self.c)) / float(2 ** self.k)

    def __repr__(self):
        return f"ZW{self.c}/2^{self.k}"


# ---------------------------------------------------------------- float matrices
_H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
MATS = {
    "H": _H,
    "S": np.diag([1, 1j]).astype(complex),
    "Sdg": np.diag([1, -1j]).astype(complex),
    "T": np.diag([1, ZETA]).astype(complex),
    "Tdg": np.diag([1, ZETA.conjugate()]).astype(complex),
    "X": np.array([[0, 1], [1, 0]], dtype=complex),
    "Y": np.array([[0, -1j], [1j, 0]], dtype=complex),
    "Z": np.diag([1, -1]).astype(complex),
    "I": np.eye(2, dtype=complex),
}
P4 = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=complex)  # |a b> -> |b a>
MATS["CNOT"] = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)  # ctrl=q0, tgt=q1
MATS["CZ"] = np.diag([1, 1, 1, -1]).astype(complex)
MATS["SWAP"] = P4

# ------------------------------------------------------------- exact ZW matrices
# Written out explicitly (zeta = ZW((0,1,0,0)), i = zeta^2 = ZW((0,0,1,0))).
_ONE, _ZERO = ZW.one(), ZW.zero()
_Z, _I, _MZ, _MI = ZW((0, 1, 0, 0)), ZW((0, 0, 1, 0)), ZW((0, 0, 0, -1)), ZW((0, 0, -1, 0))
_INV2 = ZW.inv_sqrt2()
_TOFF = {  # Toffoli = CCX, ctrl = q0, q1 ; tgt = q2 ; classical permutation (used to verify the decomposition)
    0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 7: 6, 6: 7}


def _obj(rows):
    return np.array(rows, dtype=object)


ZWMATS = {
    "H": _obj([[_INV2, _INV2], [_INV2, -_INV2]]),
    "S": _obj([[_ONE, _ZERO], [_ZERO, _I]]),
    "Sdg": _obj([[_ONE, _ZERO], [_ZERO, -_I]]),
    "T": _obj([[_ONE, _ZERO], [_ZERO, _Z]]),
    "Tdg": _obj([[_ONE, _ZERO], [_ZERO, _MZ]]),
    "X": _obj([[_ZERO, _ONE], [_ONE, _ZERO]]),
    "Y": _obj([[_ZERO, -_I], [_I, _ZERO]]),
    "Z": _obj([[_ONE, _ZERO], [_ZERO, -_ONE]]),
    "I": _obj([[_ONE, _ZERO], [_ZERO, _ONE]]),
    "CNOT": _obj([[_ONE, _ZERO, _ZERO, _ZERO], [_ZERO, _ONE, _ZERO, _ZERO],
                  [_ZERO, _ZERO, _ZERO, _ONE], [_ZERO, _ZERO, _ONE, _ZERO]]),
    "CZ": _obj([[_ONE, _ZERO, _ZERO, _ZERO], [_ZERO, _ONE, _ZERO, _ZERO],
                [_ZERO, _ZERO, _ONE, _ZERO], [_ZERO, _ZERO, _ZERO, -_ONE]]),
    "SWAP": _obj([[_ONE, _ZERO, _ZERO, _ZERO], [_ZERO, _ZERO, _ONE, _ZERO],
                  [_ZERO, _ONE, _ZERO, _ZERO], [_ZERO, _ZERO, _ZERO, _ONE]]),
}

# ------------------------------------------------------------ phase tables
# PHASE[name][inputs] = {outputs: j}; GAMMA[name] = ZW per-tensor scalar.
def _phase_table(M):
    """For a 2^a x 2^b unitary M (rows = output, cols = input) build the table."""
    n_in = int(round(np.log2(M.shape[1])))
    n_out = int(round(np.log2(M.shape[0])))
    table = {}
    gamma = None
    for ci in range(M.shape[1]):
        ins = tuple((ci >> (n_in - 1 - b)) & 1 for b in range(n_in))
        table[ins] = {}
        for ro in range(M.shape[0]):
            e = M[ro, ci]
            if abs(e) < 1e-12:
                continue
            outs = tuple((ro >> (n_out - 1 - b)) & 1 for b in range(n_out))
            mag = abs(e)
            ang = cmath.phase(e)
            # entry = gamma * zeta^j ; gamma real positive = magnitude ; angle multiple of pi/4
            jf = ang / (np.pi / 4)
            j = int(round(jf)) % 8
            assert abs(jf - round(jf)) < 1e-9, (e, ang)
            if gamma is None:
                gamma = mag
            assert abs(gamma - mag) < 1e-9, "magnitudes differ: not of the form gamma*zeta^j"
            table[ins][outs] = j
    return table, gamma


_phase_raw = {k: _phase_table(v) for k, v in MATS.items()}
PHASE = {k: v[0] for k, v in _phase_raw.items()}
GAMMA = {k: v[1] for k, v in _phase_raw.items()}


def gamma_zw(name):
    """Per-tensor scalar as an exact ZW."""
    g = GAMMA[name]
    if abs(g - 1) < 1e-12:
        return ZW.one()
    assert abs(g - 1 / np.sqrt(2)) < 1e-12
    return ZW.inv_sqrt2()


def is_diagonal_perm(name):
    """True for gates whose nonzero entries are 0/1 permutations or diagonal roots of unity."""
    return name in ("X", "CNOT", "SWAP")


def matrix_of_circuit(gates, n):
    """Full 2^n x 2^n float matrix of a circuit (gates in time order; small n only)."""
    d = 1 << n
    U = np.eye(d, dtype=complex)
    for name, qs in gates:
        G = MATS[name]
        m = len(qs)
        # embed G acting on qubits qs (q0 = most significant)
        P = np.zeros((d, d), dtype=complex)
        for col in range(d):
            bits_in = [(col >> (n - 1 - q)) & 1 for q in qs]
            idx_in = 0
            for b in bits_in:
                idx_in = (idx_in << 1) | b
            for idx_out in range(1 << m):
                e = G[idx_out, idx_in]
                if e == 0:
                    continue
                bits_out = [(idx_out >> (m - 1 - b)) & 1 for b in range(m)]
                row = col
                for q, b in zip(qs, bits_out):
                    mask = 1 << (n - 1 - q)
                    row = (row & ~mask) | (b * mask)
                P[row, col] += e
        U = P @ U
    return U


def statevector_simulate(gates, n, x_bits=None, dtype=complex, exact=False):
    """Apply gates in time order to |x_bits> (default all zero). Returns the state vector.
    exact=True uses ZW arithmetic (slow; n <= ~10)."""
    d = 1 << n
    if exact:
        psi = [ZW.zero() for _ in range(d)]
        psi[0] = ZW.one()
    else:
        psi = np.zeros(d, dtype=dtype)
        psi[0] = 1
    if x_bits is not None:
        idx = 0
        for b in x_bits:
            idx = (idx << 1) | b
        if exact:
            psi[0] = ZW.zero()
            psi[idx] = ZW.one()
        else:
            psi[0] = 0
            psi[idx] = 1
    for name, qs in gates:
        psi = apply_gate(psi, name, qs, n, exact=exact)
    return psi


def apply_gate(psi, name, qs, n, exact=False):
    """Apply one <=2-qubit gate to a state vector. qs are qubit indices (0 = most significant)."""
    m = len(qs)
    G = ZWMATS[name] if exact else MATS[name]
    d = 1 << n
    qsorted = sorted(qs, reverse=True)  # most significant first
    perm = [qs.index(q) for q in qsorted]
    # reshape so that gate qubits are the leading axes
    shape = [2] * n
    if exact:
        # plain python loops over the 2^(n-m) outer configurations
        rest = [q for q in range(n) if q not in qs]
        new = list(psi)
        # index of basis state with bits b_0..b_{n-1}: sum b_q << (n-1-q)
        def bidx(bits):
            s = 0
            for q, b in enumerate(bits):
                s |= b << (n - 1 - q)
            return s
        for outer in range(1 << (n - m)):
            bits = [0] * n
            for i, q in enumerate(rest):
                bits[q] = (outer >> (n - m - 1 - i)) & 1
            ins = []
            for v in range(1 << m):
                bb = list(bits)
                for pos, q in enumerate(qs):
                    bb[q] = (v >> (m - 1 - pos)) & 1
                ins.append(psi[bidx(bb)])
            for u in range(1 << m):
                acc = ZW.zero()
                for v in range(1 << m):
                    if ins[v].c != (0, 0, 0, 0):
                        acc = acc + G[u, v] * ins[v]
                bb = list(bits)
                for pos, q in enumerate(qs):
                    bb[q] = (u >> (m - 1 - pos)) & 1
                new[bidx(bb)] = acc
        return new
    # float path: use reshape to (2,)*(n) with axis q for qubit q
    arr = psi.reshape(shape)
    # move gate axes to the front
    arr = np.moveaxis(arr, qs, list(range(m)))
    flat = arr.reshape(1 << m, -1)
    out = G @ flat
    arr = out.reshape([2] * m + [2] * (n - m))
    arr = np.moveaxis(arr, list(range(m)), qs)
    return arr.reshape(-1)
