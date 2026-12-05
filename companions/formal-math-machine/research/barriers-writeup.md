# Why BQP ⊆ P — and P ⊊ BQP — resist every known proof technique

*A map of the barriers. Compiled 4 December 2026.*

**Scope and verification.** Written for a reader who knows P, BPP, BQP and oracles. Every cited claim was checked against a primary source (arXiv/ECCC abstract or PDF, journal page, or repository); what I could not check is marked **[unverified]**. Results announced after October 2026 are reported by their public record and none has completed peer review. A Lean check certifies that a statement follows from its definitions, not that the statement says what a headline says.

"Every known technique" is a summary, not a theorem. What is proved: relativizing and algebrizing techniques cannot settle the question in either direction; natural proofs cannot prove the separation, under standard cryptographic assumptions, along the nonuniform route. The inclusion direction carries a further, asymmetric burden — a proof of BQP ⊆ P is itself an algorithm.

| Direction | Barrier | Witness | Where |
|---|---|---|---|
| BQP ⊆ P | relativization | oracles with BQP^A ⊄ BPP^A and BQP^O ⊄ PH^O | Thm. 2.2–2.4 |
| BQP ⊆ P | algebrization | oracles A, Ã with BQP^A ⊄ BPP^Ã | Thm. 3.2 |
| BQP ⊆ P | a proof is an algorithm | no efficient simulation is known for all of BQP | §5 |
| P ⊊ BQP | relativization, algebrization | PSPACE-complete oracle: P^A = BQP^A | Prop. 2.5, §3 |
| P ⊊ BQP | natural proofs | pseudorandom functions block natural lower bounds | Thm. 4.2 |
| P ⊊ BQP | must also prove P ≠ PSPACE | — | Prop. 1.2 |

Natural proofs do not obstruct BQP ⊆ P at all: that is an upper bound, not a lower bound.

---

## 1. The statements, and what follows at once

BQP is the class of languages decided with error at most 1/3 by a uniform family of polynomial-size quantum circuits (Bernstein–Vazirani [2]). The elementary containments are

$$\mathsf{P} \subseteq \mathsf{BPP} \subseteq \mathsf{BQP} \subseteq \mathsf{PP} \subseteq \mathsf{PSPACE},$$

with BQP ⊆ P^#P from [2], BQP ⊆ PP from Adleman–DeMarrais–Huang [3], and PP ⊆ PSPACE by counting acceptance paths in polynomial space. **No inclusion in this chain is known to be strict.** "P = BQP" abbreviates BQP ⊆ P; the reverse inclusion is a theorem.

**Proposition 1.1.** If P = BQP, then integer factorization, discrete logarithm in finite fields, and elliptic-curve discrete logarithm are in P as search problems.

*Proof.* Shor [5] puts the decision versions of factoring and discrete log in BQP. Proos–Zalka [6] do the same for elliptic-curve discrete log over GF(p), and Kaye–Zalka [7] over GF(2^m). Search reduces to decision in polynomial time by self-reduction: for factoring, ask for a factor in an interval; for discrete log, recover the exponent bit-block by bit-block. □

**Proposition 1.2.** If P ≠ BQP, then P ≠ PP, hence P ≠ PSPACE.

*Proof.* If P = PSPACE, then BQP ⊆ PSPACE = P. □

So P ≠ BQP is at least as hard as P ≠ PSPACE.

**Proposition 1.3.** Neither P = NP nor P ≠ NP follows from P = BQP by relativizing means.

*Proof.* A PSPACE-complete oracle A has P^A = NP^A = BQP^A (Prop. 2.5). Fortnow–Rogers [12] build an oracle relative to which P = BQP and the polynomial hierarchy is infinite, so P ≠ NP. □

**The formal picture.** In the Lean 4 development `anthropics/formal-math/lattices`, the file `Challenge/Machine.lean` states 63 theorems tying a quantum word-RAM to Turing machines and uniform circuits. Its README lists among them "P ⊆ BPP ⊆ BQP and P ⊆ PSPACE; P^P = P, BPP^BPP = BPP, PSPACE^PSPACE = PSPACE, BQP^BQP = BQP" [38]. Nothing there reverses an inclusion. A formalization compiles what is proved; the open direction has no proof to compile. (The report that these theorems build with `#print axioms` clean and that the proof tree contains no BQP ⊆ P theorem is the commissioning session's check; I verified the public README only.)

---

## 2. Relativization

A proof *relativizes* if it stays valid when every machine is given access to an arbitrary oracle A.

**Theorem 2.1 (Baker–Gill–Solovay [1]).** There is a recursive oracle A with P^A = NP^A and a recursive oracle B with P^B ≠ NP^B.

The modern proof of the first half takes A PSPACE-complete, giving P^A = NP^A = PSPACE. The moral is that a proof of P ≠ NP must fail in some relativized world. The same three-way situation holds for BQP versus P.

**Theorem 2.2 (Bernstein–Vazirani [2]).** There is an oracle A and a language L ∈ BQP^A that any randomized classical algorithm decides only with Ω(n log n) queries to A; hence BQP^A ⊄ BPP^A. The problem is Recursive Fourier Sampling [14].

The authors put the consequence themselves: "there is no possibility of giving a mathematical proof that quantum Turing machines are more powerful than classical probabilistic Turing machines (in the unrelativized setting) unless there is a major breakthrough in complexity theory" [2].

**Theorem 2.3 (Simon [4]).** Simon's problem — given an oracle f: {0,1}^n → {0,1}^n promised to be one-to-one or two-to-one with f(x) = f(x ⊕ s) for a hidden s ≠ 0, decide which and find s — takes O(n) quantum queries but exponentially many randomized queries. Hence an oracle with an exponential BQP-versus-BPP query gap.

**Theorem 2.4 (Raz–Tal [11]).** There is a distribution D on {±1}^{2N} such that (i) a one-query quantum algorithm running in time O(log N) distinguishes D from uniform with advantage Ω(1/log N), and (ii) no constant-depth circuit of quasipolynomial size distinguishes them with advantage above polylog(N)/√N. Consequently there is an oracle O with BQP^O ⊄ PH^O.

D is a variant of Aaronson's Forrelation distribution [9, 10]. Before [11] not even an oracle separation of BQP from AM was known. Theorem 2.4 subsumes 2.2 and 2.3 as barriers, since P^O ⊆ BPP^O ⊆ PH^O.

Why it was hard is instructive ([9], §7). Every technique for proving f ∉ AC^0 shows, in one way or another, that f is not approximated by a low-degree polynomial. But by Beals et al. [8] the acceptance probability of a T-query quantum algorithm is a real multilinear polynomial of degree at most 2T. Forrelation is itself distinguished by a degree-2 polynomial, so "no low-degree approximating polynomial" cannot be the route. Raz–Tal prove their distribution pseudorandom for AC^0 by a different argument [41].

**Proposition 2.5 (converse oracle).** Let A be PSPACE-complete. Then P^A = BQP^A = PSPACE.

*Proof.* P^A = PSPACE as in Theorem 2.1. For BQP^A ⊆ PSPACE, simulate the quantum machine by a path sum, answering each oracle query in polynomial space; the recursion has polynomial depth and reuses space. Aaronson's lecture notes: "Since there are oracles A such that P^A = PSPACE^A (e.g., any PSPACE-complete oracle), it also follows that BPP^A = BQP^A for those oracles" [14]. □

**Conclusion.** A proof of BQP ⊆ P must be non-relativizing (Theorems 2.2–2.4), and a proof of BQP ⊄ P must be non-relativizing (Proposition 2.5). The PSPACE oracle is often dismissed as trivial. It is — exactly as trivial as the Baker–Gill–Solovay collapse, and exactly as effective.

Two refinements. Fortnow–Rogers [12] build, by genericity, an oracle with P = BQP and an infinite polynomial hierarchy [15]; so "P = BQP forces PH to collapse" is not relativizingly provable. And for a *random* oracle R, whether BPP^R ≠ BQP^R remains open [12], [29]. Non-relativizing proofs do exist — IP = PSPACE is the standard example — but they are the exception, and oracle results are best read as query-complexity lower bounds rather than as evidence about the unrelativized world ([9], §1.3).

---

## 3. Algebrization

Aaronson–Wigderson [16] defined a barrier that, unlike relativization, is overcome by the interactive-proof results — IP = PSPACE algebrizes — yet still blocks the central questions.

**Definition 3.1 ([16], Def. 2.3).** Let Ã be a low-degree extension of an oracle A over a finite field. An inclusion C ⊆ D *algebrizes* if C^A ⊆ D^Ã for all A, Ã; it fails to algebrize if some A, Ã have C^A ⊄ D^Ã. A separation C ⊄ D *algebrizes* if C^Ã ⊄ D^A for all A, Ã; it fails if some A, Ã have C^Ã ⊆ D^A.

In an inclusion the simulated class gets the Boolean oracle and the simulating class the algebraic one; in a separation the roles reverse. Both asymmetries are needed for the interactive-proof results to algebrize.

**Theorem 3.2 ([16], Thm. 5.11).** There exist A and its multilinear extension Ã such that

- NP^A ⊄ BPP^Ã, coNP^A ⊄ MA^Ã, P^NP^A ⊄ PP^Ã,
- **NP^A ⊄ BQP^Ã**, **BQP^A ⊄ BPP^Ã**, QMA^A ⊄ MA^Ã.

The proof transfers Raz's communication-complexity lower bounds through an algebraic-query model. The authors' index lists the theorem as "Proving NP ⊆ BQP, BPP = BQP, etc. will require non-algebrizing techniques."

**Consequences.**

- *Any proof of BQP ⊆ P is non-algebrizing* (Theorem 3.2, since P^Ã ⊆ BPP^Ã). An arithmetization argument in the style of the interactive-proof results cannot work.
- *Any proof of BQP ⊄ P is non-algebrizing too.* Take A PSPACE-complete and Ã a PSPACE-complete extension; then BQP^Ã ⊆ PSPACE = P^A. This is the one-line argument [16] gives for NP ⊄ P (§1.3.2). Aaronson–Wigderson do not state it separately for BQP, and nothing deep is being used.

**How Raz–Tal relates to this — precisely, and no more.**

1. Aaronson–Wigderson (2008) do not address BQP versus PH; their quantum items are BQP against BPP and NP, and QMA against MA. BQP versus PH stayed open until [11].
2. By Definition 3.1 the *separation* BQP ⊄ PH fails to algebrize (PSPACE pair), so no technique could prove it for all algebraic oracle pairs. Raz–Tal's theorem concerns one Boolean oracle, which is what a relativizing lower bound delivers. It is not evidence for or against the algebrization barrier.
3. What Raz–Tal add beyond relativization is methodological (§2): a black-box lower bound against a class whose standard techniques are unavailable for quantum-computed functions.

I found no source classifying Raz–Tal's technique itself as algebrizing or not; whether their argument extends to low-degree extensions of their oracle is not addressed in anything I could check **[unverified]**.

---

## 4. Natural proofs

**Definition 4.1 (Razborov–Rudich [17]).** A property of Boolean functions is *constructive* if membership is decidable in time 2^{O(n)} on the truth table, and *large* if a uniformly random f: {0,1}^n → {0,1} has it with probability at least 2^{−O(n)}. It is *useful against C* if no f ∈ C has it for large n. (Conventions on largeness vary between 1/poly(n) and 2^{−O(n)}; nothing below depends on the choice.)

**Theorem 4.2 ([17]; Arora–Barak [18], Ch. 23).** If a constructive, large property useful against P/poly exists, then there are no strong pseudorandom function generators; in particular factoring and discrete log have 2^{n^ε}-time algorithms for every ε > 0. Assuming one-way functions exist — hence, by GGM and HILL, pseudorandom functions in P/poly [19] — natural proofs cannot prove superpolynomial lower bounds for general circuits.

Razborov–Rudich also record: "Without the hardness assumption, we are able to show that [natural proofs] can not prove exponential lower bounds (for general circuits) for the discrete logarithm problem." Discrete log is in BQP, so a natural proof of an exponential *circuit* lower bound for it would be self-refuting.

**How this bears on P ≠ BQP.** That question is a lower bound against P, and there are two routes.

*(a) Nonuniform.* Exhibit L ∈ BQP with L ∉ P/poly. A proof of this by a natural property is blocked under standard cryptographic assumptions. This is the same wall as P ≠ NP.

*(b) Uniform.* Show L ∉ P while leaving L ∈ P/poly open. Here the barrier is genuinely weaker, for a structural reason. The proof of Theorem 4.2 consumes a *keyed* family {f_k}, each member a nonuniform object — a small circuit with the key hardwired. Usefulness against uniform P requires only that the property fail on each P-language at all sufficiently large input lengths. Fix k; the language x ↦ f_k(x) is in P (hardwire k). The requirement constrains the property only at large lengths and says nothing about the lengths n ≤ poly(m), m = |k|, where f_k is pseudorandom. No "uniform PRF" closes the gap: a single language L ∈ P is distinguished from random by the constructive test that recomputes L and compares truth tables. The hypothesis Theorem 4.2 would need against P is false, not merely unproved. (This observation is elementary. Regan–Sivakumar–Cai [42] discuss the uniform/nonuniform interplay and note that a *nonuniform* natural proof against P/poly ∩ EXP trivially exists.)

The uniform route is open in principle. But no natural property useful against P is known, and the known lower bounds against uniform classes — the hierarchy theorems — are not natural proofs: they do not pass through a large property of functions.

**What it does not obstruct.** BQP ⊆ P is an upper bound. A simulation is an algorithm with a correctness proof, not a property separating hard functions from easy ones. Nothing in [17] applies.

---

## 5. BQP ⊆ P is hard in a different way: a proof *is* an algorithm

Relativization and algebrization block both directions, and natural proofs block the lower-bound one. The inclusion direction has an obstacle of its own: a proof of BQP ⊆ P is, by definition, a classical algorithm that computes what a quantum computer computes, on every input, in polynomial time. One cannot argue that a simulation exists; one has to write it down.

What exists are simulations exponential in qubits or gates. BQP ⊆ P^#P [2] and BQP ⊆ PP [3] compute an amplitude as a #P or GapP value divided by 2^{poly(n)}; the path-integral simulation uses polynomial space and exponential time [14]. Every known *efficient* simulation restricts the circuit.

**Theorem 5.1 (Gottesman–Knill; Gottesman [20]).** A quantum computer performing only Clifford gates, Pauli measurements, and Clifford operations conditioned on classical bits "can be perfectly simulated in polynomial time on a probabilistic classical computer."

**Theorem 5.2 (Aaronson–Gottesman [21]).** Stabilizer circuits are simulated by a tableau algorithm without Gaussian elimination. The simulation problem is complete for ⊕L. Any n-qubit stabilizer circuit has a canonical form with O(n²/log n) gates. The algorithm extends to mixed states, to circuits with few non-stabilizer gates, and to product inputs with few measurements.

**Theorem 5.3 (Markov–Shi [22]).** A quantum circuit with T gates whose interaction graph has treewidth d is simulated deterministically in time T^{O(1)}·exp[O(d)], polynomial when d = O(log T). Log-depth circuits with geometrically local gates are therefore efficiently simulable.

**Theorem 5.4 (Bravyi–Gosset [23]).** For an n-qubit Clifford+T circuit with m gates and t T-gates, the probability of a given output string is computed in time poly(n,m) + 2^{0.5t}·t³, and w output qubits are sampled in time poly(n,m) + 2^{0.23t}·t³w³.

Valiant's matchgate circuits and non-interacting fermions form another classical family [25b]. At the level of algorithms, quantum-inspired classical methods recover some quantum speedups for low-rank matrix problems [25c]; no such argument is known for Shor's algorithm.

Each theorem bounds a resource — non-Clifford gates, treewidth — that is unbounded for general BQP circuits. That these boundaries are sharp, not merely unproven, is suggested from the other side: uniform families of commuting (IQP) circuits, which look more restricted than Clifford+T, cannot be classically sampled up to constant multiplicative error unless PH collapses to its third level [24]. Strong simulation of constant-depth circuits with adaptive measurements has the same consequence [25]. And in the black-box model Raz–Tal show that no PH algorithm simulates even a one-query quantum algorithm.

So no restriction is known under which every BQP circuit is efficiently simulable. Such a restriction would *be* the proof.

---

## 6. 2026

### 6.1 The Aaronson–Ambainis conjecture

Aaronson–Ambainis [27, Conj. 1.7] conjectured that every degree-d polynomial p: {0,1}^n → [0,1] with variance at least ε has a variable of influence at least (ε/d)^{O(1)}.

**Theorem 6.1 (Turturean [28]).** Every f: {−1,1}^n → [−1,1] of degree d ≥ 1 has a coordinate j with

$$\mathrm{Inf}_j(f) \;\ge\; \frac{\sqrt{15}}{500\pi^4}\cdot\frac{\mathrm{Var}(f)^{5/2}}{d^{6}}.$$

In the normalization of [27], some variable has influence at least (ε/d)^7.

The acceptance probability of a T-query quantum algorithm is such a polynomial, of degree 2T [8]. So the consequences derived conditionally in [27] are now unconditional [28, §1.3]:

1. A deterministic classical algorithm approximates the acceptance probability to within ε on a 1−δ fraction of inputs, using at most (4T)^8 ε^{−14} δ^{−8} queries.
2. D_{ε+δ}(f) ≤ (Q_ε(f)/δ)^{O(1)} for every Boolean f.
3. If P = P^#P, then BQP^A ⊆ AvgP^A for a random oracle A with probability 1.

*Status.* arXiv, 6 November 2026; not peer reviewed. The author reports a Lean formalization of Theorem 6.1, kernel-checked; I did not rerun the build. Blanc–Docter–Strassle–Tan [29] posted an exposition on 8 November with the weaker bound Ω(Var(p)^8/d^12). Huffstutler–Miloschewsky–Podder [30] posted a self-contained proof of about five pages on 9 November, giving O(Q(f)^6/(εδ)^2) queries for a partial function of density δ, via the completion framework of [31].

*What it implies.* Quantum query algorithms for **decision problems** are classically simulable on **most** inputs: superpolynomial quantum speedups in the query model require a promise or other structure. It also yields a near-equivalence between the random-oracle and unrelativized BPP-versus-BQP questions. One direction is classical: BPP ≠ BQP implies BPP^R ≠ BQP^R for a random R [13, 12]. The other is Claim 1.1 of [29], now unconditional: if BQP ⊄ HeurP relative to a random oracle, then PromiseBPP ≠ PromiseBQP. The equivalence is approximate because of HeurP versus BPP and promise versus language classes.

*What it does not imply.* It does not imply BQP ⊆ P. Four reasons.

- It is average-case. The simulation is correct on most of the *uniform* distribution; Simon's and Shor's algorithms run on promised inputs, a structure "that only a minuscule fraction of all inputs have" [28].
- It bounds *queries* and is meaningful only relative to an oracle. An oracle-free quantum algorithm makes none.
- It approximates an acceptance probability. It is not a worst-case decision procedure.
- It is specific to decision problems. Yamakawa–Zhandry [32] give an NP **search** problem with an exponential quantum speedup relative to a random oracle.

Aaronson: "it rules out one particular type of quantum supremacy (namely, for yes-or-no problems relative to random oracles) that we'd already conjectured didn't exist anyway" [40].

### 6.2 Claimed sub-exponential #SAT algorithms, and their analysis

On 26 October 2026 OpenAI released "The Exponential Time Hypothesis is False" [33a], dated 17 October and revised 25 October. It states that, for each fixed k ≥ 2, #k-SAT on n variables and m clauses is computable deterministically in polynomial space and time (n+m)^{O_k(1)} 2^{O_k(n log log n/√log n)}, and in 2^{O_{k,D}(n/√log n)} when m ≤ Dn. Anthropic released a second proof the same week [33b]. The claim is under examination by a group led by Impagliazzo, Paturi and Williams, who wrote that their "involvement should not be taken as certification of the claim" [36]. Lean proofs check against each lab's own statement and machine model; the passage to a textbook formulation is partly formalized and otherwise read [36].

The relevance here is BQP ⊆ P^#P. Meichanetzidis, Laakkonen, Yeung, Benedetti and Buhrman [34] work out what transfers. For a fixed gate set with root-of-unity entries (Toffoli+H, or Clifford+T with d = 3), the amplitude of an n-qubit circuit with G gates between product states is computed in time 2^d·T_#3SAT(O(n+G)) + O(2^d). The #SAT instance has O(n+G) variables, so the runtime is sub-exponential in n only when G = o(n√(log n)) [34, Cor. 7]. Shor's algorithm uses Θ(n² log n) to Θ(n³) gates and Regev's Θ(n^{3/2}); state-vector simulation at O(2^n·G) is asymptotically better in every such case. Their verdict: "the reported results improve particular simulation bounds without substantially changing the landscape of quantum advantage." A quasi-polynomial #SAT algorithm would give BQP ⊆ QP; that is not what is claimed.

### 6.3 PostBQP = PP in Lean

Aaronson's theorem [26] that PostBQP = PP has been formalized in cslib-frontier: pull request #8889, "prove PostBQP equals PP", merged 27 November 2026, establishing PostBQP_enc = PP_enc for every input encoding. It is stacked on #8888, NQP = coC₌P for uniform quantum circuits [37]. Both are machine checks of results from 1998–2005. They bear on P versus BQP only as evidence about formalization: known proofs can be compiled, and nothing compiles the open direction.

### 6.4 The rumor

On 26 November 2026 Ian Miers (University of Maryland) posted on X: "The current rumor is P = BQP. Rumors are, of course, very unreliable" [39a]. On 27 November a post announced that P = BQP had been "PROVEN" at a closed-door workshop hosted by MIT [39b]. Tarun Kathuria (Google Research) had replied the previous day: "It's not been proven at MIT. They just hosted a closed doors workshop where some of this stuff (no comment on the actual results) was shared by different labs" [39c]. As of 4 December 2026 there is no paper, preprint, named claimant or institutional statement. Web searches that day found none, and an independent status page reports no arXiv hit for such a claim through late November. No proof exists on the record.

---

## 7. What a genuine proof of BQP ⊆ P would look like

**Shape.** An explicit classical algorithm M and a theorem: for every polynomial-time quantum machine Q, M decides the language of Q with error at most 1/3, in time n^k for an explicit k. The statement "P = BQP" hides k inside a quantifier. A real proof exposes it, and k decides whether the theorem matters to anyone but a complexity theorist.

**Constraints inherited from the barriers.** The proof must be non-relativizing (Theorems 2.2–2.4) and non-algebrizing (Theorem 3.2). It cannot treat the circuit as a black box, and it cannot argue through a low-degree extension of one. It must exploit concrete structure of oracle-free quantum circuits, because relative to the oracles of Theorems 2.2–2.4 no such classical algorithm exists. Every efficient simulation known (§5) exploits such structure and pays with a resource bound.

**Machine-checkability.** In a framework like [38], the statement is a proposition over a machine model whose BQP has been proved equal to the standard one. The proof would be a program plus a correctness argument against the quantum semantics, depending only on propext, Classical.choice and Quot.sound. That is a higher standard than a paper, and a `sorry` in a Challenge file is exactly an open problem.

**Consequences.** RSA and elliptic-curve cryptography would be broken in principle (Proposition 1.1). Post-quantum schemes such as ML-KEM would be untouched by P = BQP itself, because no polynomial-time quantum algorithm for Module-LWE is known. One caveat on "untouched": on 30 November 2026 Anthropic released four lattice papers with a Lean formalization, whose first paper claims "galactic quasi-polynomial quantum algorithms" — for instance a quantum program solving search Module-LWE in time 2^{c·rank^8·(log₂ n)^2} — and whose README states that "the algorithms are not practical for the parameter sets of ML-KEM and ML-DSA" [38]. These are unrefereed claims. If a BQP ⊆ P simulation extended to superpolynomial time bounds, they would yield classical quasi-polynomial algorithms — still not a polynomial-time break.

**"In principle."** An n^50 simulation would be a landmark theorem and useless to an attacker: at n = 2048, 2048^50 = 2^550. The 2026 record shows how wide the gap between asymptotic and usable can be. The Aaronson–Ambainis simulation costs (4T)^8 ε^{−14} δ^{−8} queries [28]. Dias–Lima [35], taking the #SAT proofs at face value, extract constants under which the certified running time stays above 2^n, at bounded clause density, for any input that could be written down. And the lattice algorithms are "galactic" by their authors' own description [38].

---

## 8. References

1. T. Baker, J. Gill, R. Solovay. Relativizations of the P =? NP question. *SIAM J. Comput.* 4(4):431–442, 1975. DOI 10.1137/0204037.
2. E. Bernstein, U. Vazirani. Quantum complexity theory. *STOC 1993*, pp. 11–20 (DOI 10.1145/167088.167097); *SIAM J. Comput.* 26(5):1411–1473, 1997 (DOI 10.1137/S0097539796300921).
3. L. Adleman, J. DeMarrais, M.-D. Huang. Quantum computability. *SIAM J. Comput.* 26(5):1524–1540, 1997. DOI 10.1137/S0097539795293639.
4. D. Simon. On the power of quantum computation. *FOCS 1994*, pp. 116–123 (DOI 10.1109/SFCS.1994.365701); *SIAM J. Comput.* 26(5):1474–1483, 1997.
5. P. Shor. Algorithms for quantum computation: discrete logarithms and factoring. *FOCS 1994*, pp. 124–134; *SIAM J. Comput.* 26(5):1484–1509, 1997; arXiv:quant-ph/9508027.
6. J. Proos, C. Zalka. Shor's discrete logarithm quantum algorithm for elliptic curves. *Quantum Inf. Comput.* 3(4):317–344, 2003. arXiv:quant-ph/0301141.
7. P. Kaye, C. Zalka. Optimized quantum implementation of elliptic curve arithmetic over binary fields. *Quantum Inf. Comput.* 5(6):474–491, 2005. arXiv:quant-ph/0407095.
8. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. *J. ACM* 48(4):778–797, 2001. arXiv:quant-ph/9802049.
9. S. Aaronson. BQP and the polynomial hierarchy. *STOC 2010*, pp. 141–150. arXiv:0910.4698.
10. S. Aaronson, A. Ambainis. Forrelation: a problem that optimally separates quantum from classical computing. *STOC 2015*, pp. 307–316. arXiv:1411.5729.
11. R. Raz, A. Tal. Oracle separation of BQP and PH. ECCC TR18-107 (2018); *STOC 2019*, pp. 13–23 (DOI 10.1145/3313276.3316315); *J. ACM* 69(4), Art. 30, 2022 (DOI 10.1145/3530258).
12. L. Fortnow, J. Rogers. Complexity limitations on quantum computation. *J. Comput. Syst. Sci.* 59(2):240–252, 1999. arXiv:cs/9811023.
13. C. Bennett, J. Gill. Relative to a random oracle A, P^A ≠ NP^A ≠ co-NP^A with probability 1. *SIAM J. Comput.* 10(1):96–113, 1981.
14. S. Aaronson. Lecture notes, 28th McGill Invitational Workshop on Computational Complexity (Bellairs, 2016). scottaaronson.com/barbados-2016.pdf.
15. S. Aaronson, D. Ingram, W. Kretschmer. The acrobatics of BQP. arXiv:2111.10409.
16. S. Aaronson, A. Wigderson. Algebrization: a new barrier in complexity theory. ECCC TR08-005; *STOC 2008*; *ACM Trans. Comput. Theory* 1(1):2, 2009. DOI 10.1145/1490270.1490272.
17. A. Razborov, S. Rudich. Natural proofs. *STOC 1994*, pp. 204–213; *J. Comput. Syst. Sci.* 55(1):24–35, 1997. DOI 10.1006/jcss.1997.1494.
18. S. Arora, B. Barak. *Computational Complexity: A Modern Approach*. Cambridge University Press, 2009, Ch. 23.
19. O. Goldreich, S. Goldwasser, S. Micali. How to construct random functions. *J. ACM* 33(4):792–807, 1986. — J. Håstad, R. Impagliazzo, L. Levin, M. Luby. A pseudorandom generator from any one-way function. *SIAM J. Comput.* 28(4):1364–1396, 1999.
20. D. Gottesman. The Heisenberg representation of quantum computers. arXiv:quant-ph/9807006; *Proc. XXII Int. Colloq. Group Theoretical Methods in Physics* (1999), pp. 32–43.
21. S. Aaronson, D. Gottesman. Improved simulation of stabilizer circuits. *Phys. Rev. A* 70, 052328 (2004). arXiv:quant-ph/0406196.
22. I. Markov, Y. Shi. Simulating quantum computation by contracting tensor networks. *SIAM J. Comput.* 38(3):963–981, 2008. DOI 10.1137/050644756. arXiv:quant-ph/0511069.
23. S. Bravyi, D. Gosset. Improved classical simulation of quantum circuits dominated by Clifford gates. *Phys. Rev. Lett.* 116, 250501 (2016). arXiv:1601.07601.
24. D. Shepherd, M. Bremner. Temporally unstructured quantum computation. *Proc. R. Soc. A* 465:1413–1439 (2009). — M. Bremner, R. Jozsa, D. Shepherd. Classical simulation of commuting quantum computations implies collapse of the polynomial hierarchy. *Proc. R. Soc. A* 467:459–472 (2011). arXiv:1005.1407.
25. B. Terhal, D. DiVincenzo. Adaptive quantum computation, constant depth quantum circuits and Arthur–Merlin games. *Quantum Inf. Comput.* 4(2):134–145, 2004. arXiv:quant-ph/0205133.
25b. L. Valiant. Quantum circuits that can be simulated classically in polynomial time. *SIAM J. Comput.* 31(4):1229–1254, 2002. DOI 10.1137/S0097539700377025. — B. Terhal, D. DiVincenzo. Classical simulation of noninteracting-fermion quantum circuits. *Phys. Rev. A* 65, 032325 (2002). arXiv:quant-ph/0108010.
25c. E. Tang. A quantum-inspired classical algorithm for recommendation systems. *STOC 2019*, pp. 217–228. DOI 10.1145/3313276.3316310. arXiv:1807.04271.
26. S. Aaronson. Quantum computing, postselection, and probabilistic polynomial-time. *Proc. R. Soc. A* 461(2063):3473–3482, 2005. DOI 10.1098/rspa.2005.1546. arXiv:quant-ph/0412187; ECCC TR05-003.
27. S. Aaronson, A. Ambainis. The need for structure in quantum speedups. *Theory of Computing* 10(6):133–166, 2014. DOI 10.4086/toc.2014.v010a006. arXiv:0911.0996.
28. D. Turturean. A proof of the Aaronson–Ambainis conjecture. arXiv:2611.09773 (6 Nov 2026). Lean formalization: github.com/physical-superintelligence/aaronson-ambainis.
29. G. Blanc, J. Docter, C. Strassle, L.-Y. Tan. Proof of the Aaronson–Ambainis conjecture: an exposition. arXiv:2611.11626 (8 Nov 2026).
30. T. Huffstutler, D. Miloschewsky, S. Podder. A short proof of the Aaronson–Ambainis conjecture via the completion framework. arXiv:2611.12795 (9 Nov 2026).
31. T. Huffstutler, U. Kapshikar, D. Miloschewsky, S. Podder. A framework for ruling out quantum speedups. *MFCS 2026*, LIPIcs 386, 10:1–10:17. DOI 10.4230/LIPIcs.MFCS.2026.10. arXiv:2603.29256.
32. T. Yamakawa, M. Zhandry. Verifiable quantum advantage without structure. *FOCS 2022*; *J. ACM* 71(3):20, 2024. arXiv:2204.02063.
33a. OpenAI. The Exponential Time Hypothesis is false. Manuscript dated 17 Oct 2026, revised 25 Oct 2026, released 26 Oct 2026. github.com/openai/math.
33b. Anthropic (Claude). A 2^o(n) time algorithm for 3-SAT. 26 Oct 2026. github.com/anthropics/formal-math, `eth/`.
34. K. Meichanetzidis, T. Laakkonen, R. Yeung, M. Benedetti, H. Buhrman. Implications of sub-exponential counting for quantum advantage. arXiv:2611.41566 (30 Nov 2026).
35. F. Dias, Y. Lima. Limits and constants of OpenAI's claimed ETH refutation. arXiv:2611.00517 (31 Oct 2026).
36. R. Impagliazzo, R. Paturi, R. Williams. ETH refutation: examination and discussion. ethdiscussion.blog, 26 Oct 2026. — T. Howarth, *Science*, 28 Oct 2026, DOI 10.1126/science.z3zo39t.
37. cslib-community/cslib-frontier, github.com/cslib-community/cslib-frontier: PR #8889 "feat(complexity): prove PostBQP equals PP" (merged 27 Nov 2026); PR #8888 "prove NQP equals coC₌P for uniform quantum circuits" (merged 27 Nov 2026).
38. Anthropic. Four papers on lattices: a Lean 4 formalization. github.com/anthropics/formal-math/tree/main/lattices (README; `Challenge/Machine.lean`), 30 Nov 2026.
39. I. Miers, X post, 26 Nov 2026: x.com/secparam/status/2126079107817787693 (39a). — Haider, X post, 27 Nov 2026: x.com/haider1/status/2126213181366534645 (39b). — T. Kathuria, X reply, 26 Nov 2026, in the thread of the preceding post (39c).
40. S. Aaronson. Aaronson–Ambainis conjecture proved! (By AI, of course). Shtetl-Optimized, 8 Nov 2026. scottaaronson.blog/?p=10295.
41. B. Barak, J. Błasiak. On the Raz–Tal oracle separation of BQP and PH. Windows On Theory, 17 Jun 2018.
42. K. Regan, D. Sivakumar, J.-y. Cai. Pseudorandom generators, measure theory, and natural proofs. *FOCS 1995*.

---

## Appendix: verification notes and corrections to the brief

**Checked directly.** Aaronson–Wigderson Definition 2.3 and Theorem 5.11 (read from the full 50-page paper, with the oracle placement in items (iv) and (v) confirmed from the proof sketch); Turturean Theorem 1.1, Corollary 1.2 and §1.3; the exposition's Claim 1.1 and Theorem 1; the Stony Brook Theorem 2; Meichanetzidis et al. Theorem 4 and Corollary 7; the cslib-frontier pull requests; the lattices README; the X posts of Miers and of the "PROVEN" claim, with Kathuria's reply in its thread.

**Corrections to the commissioning brief.**

- The Stony Brook paper is arXiv:2611.12795, posted 9 November 2026, by Huffstutler, Miloschewsky and Podder — not December, and in that order.
- "Aaronson–Gottesland" is Aaronson–Gottesman (2004).
- Bravyi–Gosset (2016) concerns Clifford+T circuits with few T gates ("low magic"). The IQP non-simulability results are Shepherd–Bremner (2009) and Bremner–Jozsa–Shepherd (2011), cited separately.
- Proos–Zalka treat elliptic curves over GF(p) only; binary fields are Kaye–Zalka (2005).
- Bernstein–Vazirani appeared at STOC 1993 (journal version 1997). Raz–Tal is on ECCC, in STOC 2019 and JACM 2022; I found no arXiv version.

**Not independently verified.** Lean builds (Aaronson–Ambainis, lattices, cslib-frontier) were not rerun. The `#print axioms` result and the absence of a BQP ⊆ P theorem in the lattices proof tree are as reported by the commissioning session. The algebrization failure of the separation BQP ⊄ P is my composition of two cited statements, not a quoted theorem. The claim that the barrier is weaker for uniform P (§4, route b) is argued from first principles, with [42] as context.
