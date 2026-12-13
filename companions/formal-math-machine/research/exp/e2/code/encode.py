"""Encode the eight counting instances N_r (Meichanetzidis-Laakkonen-Yeung-Benedetti-Buhrman,
arXiv:2611.41566, Lem. 2-3) of a Clifford+T circuit.

QUANTITY ENCODED: the complex amplitude  <y|U|x>  of the circuit U between computational basis
states x (input) and y (output).  With zeta = exp(2 pi i/8):

    <y|U|x> = Gamma * sum_{r=0}^{7} zeta^r * N_r

Gamma = prod_g gamma_g  (gamma_H = 1/sqrt(2), gamma_g = 1 otherwise) -- an exact element of
Z[zeta,1/2].  N_r = number of path assignments z of the wire segments such that every gate tensor
entry on the path is nonzero, the boundary segments equal x and y, and  sum_g j_g(z) = r mod 8,
where entry_g(in,out) = gamma_g * zeta^{j_g}.  By Lem. 2-3 each N_r is the number of satisfying
assignments of a 3-CNF Phi_r over O(n+G) variables.

Two count-preserving encodings (every auxiliary variable is a function of the path variables, so
#SAT(Phi_r) = N_r exactly, no multiplicative factor):

  lean  : structured gadgets (H: j2 <-> in & out ; diagonal gates: out=in, j_b <-> in ; CNOT/X:
          XOR relations ; CZ: j2 <-> in1 & in2 ; SWAP), a mod-8 running-sum adder in Tseytin form,
          constant bits folded.  Clause width <= 3.
  paper : the literal construction of Lem. 2 + 3: truth-table CNF of every 0/1 tensor
          (S_g over the gate's wire bits and j_g ; P_g over j_g, q_{g-1}, q_g ; boundary tensors
          q_0 = 0, q_G = r) followed by a count-preserving Tseytin chain down to width 3.

Literal encoding for DIMACS: variable v >= 1, literal 2v (positive) / 2v+1 (negative); negation
of a literal l is l ^ 1.  Variable 1 is reserved and forced TRUE; literal 2 = TRUE, 3 = FALSE.
"""
from cliffordt import PHASE, GAMMA, ZW

TRUE_VAR = 1
T = 2 * TRUE_VAR
F = 2 * TRUE_VAR + 1


class CNF:
    def __init__(self):
        self.nvars = 1
        self.clauses = [(T,)]

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def new_vars(self, k):
        vs = list(range(self.nvars + 1, self.nvars + k + 1))
        self.nvars += k
        return vs

    def add(self, *lits):
        self.clauses.append(tuple(lits))

    def stats(self):
        from collections import Counter
        c = Counter(len(cl) for cl in self.clauses)
        return {"nvars": self.nvars, "nclauses": len(self.clauses), "width_hist": dict(sorted(c.items()))}

    def to_dimacs(self, comment=""):
        out = [f"c {comment}", f"p cnf {self.nvars} {len(self.clauses)}"]
        for cl in self.clauses:
            out.append(" ".join(str((l >> 1) if l % 2 == 0 else -(l >> 1)) for l in cl) + " 0")
        return "\n".join(out) + "\n"

    def primal_graph(self):
        """Adjacency sets of the variable-interaction graph (variables sharing a clause)."""
        adj = [set() for _ in range(self.nvars + 1)]
        for cl in self.clauses:
            vs = [l >> 1 for l in cl]
            for i in range(len(vs)):
                for j in range(i + 1, len(vs)):
                    if vs[i] != vs[j]:
                        adj[vs[i]].add(vs[j])
                        adj[vs[j]].add(vs[i])
        return adj


class Builder:
    """Gadget helpers with constant folding."""

    def __init__(self, cnf):
        self.cnf = cnf
        self.n_aux = 0

    def fresh(self):
        self.n_aux += 1
        return 2 * self.cnf.new_var()

    def EQUIV(self, a, b):
        """a <-> b"""
        if a == T:
            self.cnf.add(b)
        elif a == F:
            self.cnf.add(b ^ 1)
        elif b == T:
            self.cnf.add(a)
        elif b == F:
            self.cnf.add(a ^ 1)
        elif a != b:
            self.cnf.add(a ^ 1, b)
            self.cnf.add(a, b ^ 1)

    def AND(self, a, b, out):
        """out <-> (a AND b)"""
        if a == F or b == F:
            self.cnf.add(out ^ 1)
        elif a == T:
            self.EQUIV(b, out)
        elif b == T:
            self.EQUIV(a, out)
        else:
            self.cnf.add(a ^ 1, b ^ 1, out)
            self.cnf.add(a, out ^ 1)
            self.cnf.add(b, out ^ 1)

    def XOR2(self, a, b, out):
        """out <-> (a XOR b)"""
        if a == F:
            self.EQUIV(b, out)
        elif b == F:
            self.EQUIV(a, out)
        elif a == T:
            self.EQUIV(b, out ^ 1)
        elif b == T:
            self.EQUIV(a, out ^ 1)
        else:
            self.cnf.add(a ^ 1, b ^ 1, out ^ 1)
            self.cnf.add(a, b, out ^ 1)
            self.cnf.add(a, b ^ 1, out)
            self.cnf.add(a ^ 1, b, out)

    def OR2(self, a, b, out):
        """out <-> (a OR b)"""
        if a == T or b == T:
            self.cnf.add(out)
        elif a == F:
            self.EQUIV(b, out)
        elif b == F:
            self.EQUIV(a, out)
        else:
            self.cnf.add(a ^ 1, out)
            self.cnf.add(b ^ 1, out)
            self.cnf.add(a, b, out ^ 1)


def _lit(v, val):
    return 2 * v if val else 2 * v + 1


class PathSum:
    """Wire segments and phase tables of a circuit opened on basis states x, y."""

    def __init__(self, gates, n_qubits, x_bits, y_bits):
        self.gates = list(gates)
        self.n = n_qubits
        cur = list(range(n_qubits))
        self.nseg = n_qubits
        seg_in, seg_out = [], []
        for name, qs in self.gates:
            seg_in.append([cur[q] for q in qs])
            outs = []
            for q in qs:
                outs.append(self.nseg)
                cur[q] = self.nseg
                self.nseg += 1
            seg_out.append(outs)
        self.seg_in, self.seg_out, self.final_seg = seg_in, seg_out, list(cur)
        assert len(x_bits) == n_qubits and len(y_bits) == n_qubits
        self.x_bits, self.y_bits = list(x_bits), list(y_bits)
        self.phase = [PHASE[name] for name, _ in self.gates]
        self.gamma = ZW.one()
        for name, _ in self.gates:
            if abs(GAMMA[name] - 1) > 1e-12:
                self.gamma = self.gamma * ZW.inv_sqrt2()

    def gate_segments(self, g):
        """Wire segments of gate g in the order [in_1, out_1, (in_2, out_2)]."""
        s = [self.seg_in[g][0], self.seg_out[g][0]]
        if len(self.seg_in[g]) == 2:
            s += [self.seg_in[g][1], self.seg_out[g][1]]
        return s

    def wire_graph_edges(self):
        """Path-sum (tensor-network) graph: the segments of each gate form a clique."""
        E = []
        for g in range(len(self.gates)):
            vs = self.gate_segments(g)
            for i in range(len(vs)):
                for j in range(i + 1, len(vs)):
                    E.append((vs[i], vs[j]))
        return E

    def interaction_edges(self):
        """Qubit interaction graph: (q1,q2) if some 2-qubit gate acts on both."""
        E = set()
        for name, qs in self.gates:
            if len(qs) == 2:
                E.add((min(qs), max(qs)))
        return sorted(E)


# ----------------------------------------------------------------------------- lean encoder
def encode_lean(gates, n_qubits, x_bits, y_bits, r, extra_phase=1.0 + 0j):
    P = PathSum(gates, n_qubits, x_bits, y_bits)
    C = CNF()
    B = Builder(C)
    seg = C.new_vars(P.nseg)
    for q in range(n_qubits):
        C.add(_lit(seg[q], x_bits[q]))
        C.add(_lit(seg[P.final_seg[q]], y_bits[q]))
    qs = [None, None, None]           # running sum bits [b0, b1, b2]: variable or None (= constant 0)
    jbits_all = []
    for g, (name, _) in enumerate(P.gates):
        vs = [seg[s] for s in P.gate_segments(g)]        # segment VARIABLES
        tab = P.phase[g]
        mask = 0
        for d in tab.values():
            for j in d.values():
                mask |= j
        jb = [C.new_var() if (mask >> b) & 1 else None for b in range(3)]      # [b0, b1, b2]
        jbits_all.append(jb)
        _gate_gadget(B, name, vs, jb)
        qs = _adder(B, jb, qs)
    for b in range(3):
        if qs[b] is None:
            if (r >> b) & 1:
                C.add(F)                                     # contradiction: no path has this phase
        else:
            C.add(_lit(qs[b], (r >> b) & 1))
    meta = {"n_segments": P.nseg, "G": len(gates), "n_qubits": n_qubits,
            "gamma_c": P.gamma.c, "gamma_k": P.gamma.k, "extra_phase": complex(extra_phase),
            "n_aux": B.n_aux, "segvar": seg, "pathsum": P}
    return C, meta


def _gate_gadget(B, name, vs, jb):
    """Wire constraints and phase bits of one gate.  vs = segment variables [in1,out1,(in2,out2)];
    jb = phase-bit variables [b0,b1,b2] (None where the bit is identically 0)."""
    C = B.cnf
    i1, o1 = 2 * vs[0], 2 * vs[1]
    if name == "H":                       # j = 4*in*out
        B.AND(i1, o1, 2 * jb[2])
    elif name in ("S", "Sdg", "T", "Tdg", "Z"):   # out = in ; j_b = in for bits of the coefficient
        c = {"S": 2, "Sdg": 6, "T": 1, "Tdg": 7, "Z": 4}[name]
        B.EQUIV(i1, o1)
        for b in range(3):
            if jb[b] is not None:
                B.EQUIV(i1, 2 * jb[b])
    elif name == "X":
        B.EQUIV(i1 ^ 1, o1)
    elif name == "Y":                     # out = not in ; j = 2 (out=1) or 6 (out=0): b1 = 1, b2 = not out
        B.EQUIV(i1 ^ 1, o1)
        C.add(2 * jb[1])
        B.EQUIV(o1 ^ 1, 2 * jb[2])
    elif name == "CNOT":
        B.EQUIV(i1, o1)
        B.XOR2(2 * vs[2], i1, 2 * vs[3])
    elif name == "CZ":
        B.EQUIV(i1, o1)
        B.EQUIV(2 * vs[2], 2 * vs[3])
        B.AND(i1, 2 * vs[2], 2 * jb[2])
    elif name == "SWAP":
        B.EQUIV(i1, 2 * vs[3])
        B.EQUIV(2 * vs[2], o1)
    else:
        raise ValueError(name)


def _adder(B, jb, qs):
    """Running sum qs (3 bits) plus phase jb (3 bits) mod 8 -> new bits."""
    out = [None, None, None]
    carry = None
    for b in range(3):
        x, y = qs[b], jb[b]
        # sum bit = x ^ y ^ carry
        if x is None and y is None and carry is None:
            s = None
        else:
            v = B.cnf.new_var()
            s = 2 * v
            terms = [2 * t for t in (x, y) if t is not None] + ([carry] if carry is not None else [])
            acc = terms[0]
            for t in terms[1:]:
                nv = B.fresh()
                B.XOR2(acc, t, nv)
                acc = nv
            B.EQUIV(acc, s)
        out[b] = s >> 1 if s is not None else None
        # next carry = maj(x, y, carry)
        if y is None:
            nxt = None
            if x is not None and carry is not None:
                nxt = B.fresh()
                B.AND(2 * x, carry, nxt)
        elif carry is None:
            nxt = None
            if x is not None:
                nxt = B.fresh()
                B.AND(2 * x, 2 * y, nxt)
        else:
            # maj(x, y, carry) = (x and y) xor (carry and (x xor y));  x may be the constant 0
            u = B.fresh()
            B.AND(F if x is None else 2 * x, 2 * y, u)
            t = B.fresh()
            if x is None:
                B.EQUIV(2 * y, t)             # x xor y = y
            else:
                B.XOR2(2 * x, 2 * y, t)
            v = B.fresh()
            B.AND(t, carry, v)
            nxt = B.fresh()
            B.XOR2(u, v, nxt)
        carry = nxt
    return out


# ----------------------------------------------------------------------------- paper encoder
def encode_paper(gates, n_qubits, x_bits, y_bits, r, extra_phase=1.0 + 0j):
    """Literal Lem. 2 + 3 encoding (truth-table CNF + count-preserving Tseytin chains)."""
    P = PathSum(gates, n_qubits, x_bits, y_bits)
    C = CNF()
    B = Builder(C)
    seg = C.new_vars(P.nseg)
    for q in range(n_qubits):
        C.add(_lit(seg[q], x_bits[q]))
        C.add(_lit(seg[P.final_seg[q]], y_bits[q]))
    G = len(gates)
    jv = [C.new_vars(3) for _ in range(G)]            # [b0,b1,b2]
    qv = [C.new_vars(3) for _ in range(G + 1)]
    for b in range(3):
        C.add(_lit(qv[0][b], False))
        C.add(_lit(qv[G][b], (r >> b) & 1))
    for g in range(G):
        vs = [seg[s] for s in P.gate_segments(g)]      # segment VARIABLES
        tab = P.phase[g]
        bits = list(vs) + jv[g]                        # order: in1,out1,(in2,out2), j_b0,j_b1,j_b2
        valid = set()
        for ins, d in tab.items():
            for outs, j in d.items():
                assign = []
                for k in range(len(ins)):
                    assign += [ins[k], outs[k]]
                assign += [(j >> b) & 1 for b in range(3)]
                valid.add(tuple(assign))
        _truth_table(B, bits, valid)
        bitsP = jv[g] + qv[g] + qv[g + 1]
        validP = set()
        for j in range(8):
            for a in range(8):
                c = (a + j) % 8
                validP.add(tuple((j >> b) & 1 for b in range(3)) + tuple((a >> b) & 1 for b in range(3))
                           + tuple((c >> b) & 1 for b in range(3)))
        _truth_table(B, bitsP, validP)
    meta = {"n_segments": P.nseg, "G": G, "n_qubits": n_qubits,
            "gamma_c": P.gamma.c, "gamma_k": P.gamma.k, "extra_phase": complex(extra_phase),
            "n_aux": B.n_aux, "segvar": seg, "pathsum": P}
    return C, meta


def _truth_table(B, bits, valid):
    """Clauses forbidding every assignment of `bits` outside `valid`; wide clauses are reduced by
    an equivalence chain  y1 <-> (l1 or l2), y2 <-> (y1 or l3), ... , final clause (y or l_n)."""
    n = len(bits)
    for a in range(1 << n):
        if a in valid:
            continue
        lits = [_lit(bits[i], ((a >> i) & 1) == 0) for i in range(n)]     # literal false under a
        if n <= 3:
            B.cnf.add(*lits)
            continue
        acc = lits[0]
        for k in range(1, n - 1):
            y = B.fresh()
            B.OR2(acc, lits[k], y)
            acc = y
        B.cnf.add(acc, lits[n - 1])


# ----------------------------------------------------------------------------- reconstruction
def amplitude_from_counts(counts, meta, with_extra_phase=True):
    """Exact ZW amplitude Gamma * sum_r zeta^r N_r (optionally times the recorded dropped phase)."""
    acc = ZW.zero()
    for r, cnt in enumerate(counts):
        acc = acc + ZW.from_int(int(cnt)) * ZW.zeta_power(r)
    amp = acc * ZW(meta["gamma_c"], meta["gamma_k"])
    if with_extra_phase:
        return amp, complex(meta["extra_phase"])
    return amp


def direct_path_counts(gates, n_qubits, x_bits, y_bits):
    """N_r by brute-force enumeration of all path assignments (tiny circuits only)."""
    P = PathSum(gates, n_qubits, x_bits, y_bits)
    counts = [0] * 8
    G = len(gates)
    # segments: nseg variables; assign in order with pruning through gates
    assign = [0] * P.nseg
    for q in range(n_qubits):
        assign[q] = x_bits[q]
    # depth-first over output segments of each gate in time order
    def rec(g, psum):
        if g == G:
            # boundary
            for q in range(n_qubits):
                if assign[P.final_seg[q]] != y_bits[q]:
                    return
            counts[psum % 8] += 1
            return
        ins = tuple(assign[s] for s in P.seg_in[g])
        d = P.phase[g][ins]
        k = len(P.seg_in[g])
        for o in range(1 << k):
            outs = tuple((o >> (k - 1 - i)) & 1 for i in range(k))
            if outs not in d:
                continue
            for i in range(k):
                assign[P.seg_out[g][i]] = outs[i]
            rec(g + 1, psum + d[outs])
    rec(0, 0)
    return counts, P
