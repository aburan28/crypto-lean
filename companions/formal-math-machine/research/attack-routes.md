# Attack routes toward a proof that BQP ⊆ P — map and known obstructions

**Workstream WS-D** · 2026-12-04 · program `p-vs-bqp` (rules in `README.md`) · sources in `src/` (papers) and `src/web/` (pages fetched today)

## 0. Conventions, status of the goal, and the target statement

**How to read this.** Each route has five items: (1) idea, (2) strongest known result, (3) known obstruction, (4) the precise open question a proof must settle, (5) status. Status labels: **RX** = rigorously excluded as stated; **OO** = obstructed but open; **UX** = essentially unexplored. Every citation was fetched today (arXiv API, arXiv HTML/PDF, blog or publisher HTML) or is flagged **unverified**. 2026 preprints are unrefereed; where a Lean check is author-reported, I say so.

**Status of the goal.** `BQP ⊆ P` is open. The "proven at MIT" rumor of 26 Nov 2026 was denied on the record by a workshop participant ("It's not been proven at MIT. They just hosted a closed doors workshop"; cryptography-related results had been "distorted to claim factoring or bqp=p") [R3]. No paper, preprint or named author claims a proof [R3]. A fresh unconfirmed claim of 4 Dec 2026 (M. Shkreli, citing unnamed "sources") that OpenAI disclosed a P=BQP proof to US intelligence has no document behind it [R3]. An arXiv full-text search today for `"P = BQP" OR "BQP vs P" OR "BPP versus BQP" OR "classical simulation of quantum computation in polynomial time"` returns three records: [AA14], a 2008 thesis, and [FR99]. That is a negative search, not a proof of absence. Aaronson, 27 Nov 2026: "BPP=BQP would be a shock that would force us all to recalibrate … BPP≠BQP, by contrast, would 'merely' confirm what most of us guessed, but as a first step would require proving P≠PSPACE" [R2].

### 0.1 The target, written so that every route can be measured against it

* **Class form.** Every L ∈ BQP is in P. P ⊆ BPP ⊆ BQP ⊆ PP ⊆ PSPACE and no inclusion is known to be strict [R19, R37].
* **Circuit form (what algorithms attack).** A deterministic poly-time algorithm that, given a Clifford+T circuit C of size poly(n), approximates its acceptance probability to additive 1/poly(n). This problem is BQP-complete; inverse-polynomial *additive* approximation of an amplitude is BQP-hard [R7 §2]. {H,T,CNOT} suffices with constant compilation overhead at inverse-polynomial error [R34].
* **What is not required: exact amplitudes.** For Clifford+T the exact amplitude is a fixed complex combination of eight #3-SAT counts [R7 Lem. 3, Thm 4], so exact evaluation lives in FP^#P. Exact output probabilities ("strong simulation") are #P-complete even for Clifford circuits whose *sampling* is easy [R29]. Conversely, Stockmeyer-style relative-error estimates of the eight counts do not combine because the terms cancel; "if this were possible, it would imply that BQP ⊆ BPP^NP, which is unlikely" [R7 §5].

### 0.2 Barriers that bind every route

* **Relativization.** Oracles separate (BQP^A ⊄ BPP^A [R19]; BQP^A ⊄ PH^A [R18]) and oracles collapse (a #P-complete oracle makes P^A = BQP^A [R7 §2]). Any proof must be non-relativizing.
* **Algebrization.** There are A and a low-degree extension Ã with BQP^A ⊄ BPP^Ã, so "BPP = BQP", hence P = BQP, requires non-algebrizing techniques [R22 Thm 5.11(v)]. No known upper-bound technique outside arithmetization is available, which is the top-level obstruction for all routes below.
* **Black-box decision problems are settled in the average-case, query sense (§E); black-box search and sampling are separated against us (§E, §A4).**
* Natural proofs constrain lower bounds, not this upper bound.

## A. Direct classical simulation of circuits

### A1. Path-sum amplitudes through counting

1. **Idea.** An amplitude is a weighted sum over 2^{O(n+G)} computational-basis histories. Evaluate it, exactly or to additive error, by reducing to #SAT or to counting zeros of low-degree polynomials over F₂ [R24], then apply the best counting algorithm.
2. **Strongest results.** With a #P oracle, BQP is simulable [R7 §2]. Determining a quantum computation's output is equivalent to counting solutions of polynomials over F₂; for {H,Z,CZ,CCZ} circuits, amplitudes correspond to counting zeros of a degree-3 polynomial [R24]. **2026:** two lab preprints (OpenAI; Anthropic) claim deterministic #k-SAT in 2^{O(n·loglog n/√log n)}, and 2^{O(n/√log n)} for sparse instances, each with a Lean 4 formalization of its stated theorem. Neither is refereed; OpenAI's Lean covers only the weaker exponent; a working group (Impagliazzo, Paturi, Williams) will examine OpenAI's proof [R8]. Taking the claims as given: a Clifford+T amplitude costs 2^d·T_#3SAT(O(n+G)) + O(2^d) [R7 Thm 4]; the runtime is sub-exponential in n exactly when G = o(n·√log n) [R7 Cor. 7]; sub-exponential exact *sampling* holds for O(n)-gate circuits from any fixed algebraic gate set and for {H,Z,CZ,CCZ} circuits with O(n) Hadamards and up to about n^{11/10} diagonal gates [R9].
3. **Obstruction.** The counting instance has v = Θ(n+G) variables, so the exponent tracks the gate count. Shor's circuit has G = Θ(n² log n) (Θ(n^{3/2}) with Regev's algorithm), so 2^{Θ(v/√log v)} is exponential in n, and state-vector simulation (2^n·G) wins whenever G is super-linear [R7 §3–4]. Direct SAT encodings of factoring beat simulating the quantum circuit [R7]. Sub-exponential simulation of *all* poly-size circuits needs a quasi-polynomial #k-SAT algorithm, which would give BQP ⊆ QP [R7 §5]. No relativizing or algebrizing proof can finish the job (§0.2).
4. **Open question.** Is #k-SAT, or equivalently contraction of constant-degree Boolean tensor networks [R7 Lem. 2], solvable in 2^{(log v)^{O(1)}} time, or in poly time? Nothing rigorous excludes it after the ETH-refutation claims, but poly time would collapse PH, far more than P = BQP.
5. **Status. OO.** Plausibility low: the new results "improve particular simulation bounds without substantially changing the landscape of quantum advantage" [R7].

### A2. Tensor-network contraction

1. **Idea.** Contract the gate tensor network exactly (variable elimination along a tree decomposition) or approximately (truncated bond dimension).
2. **Strongest results.** A T-gate circuit whose interaction graph has treewidth d is simulated deterministically in T^{O(1)}·exp(O(d)), polynomial when d = O(log T); log-depth local circuits are covered [R23]. Treewidth reaches Θ(n) already at depth four [R7, citing R23 Thm 1.7]. The sharpest 2026 #SAT bounds are themselves tensor-contraction theorems: bounded-degree bipartite Boolean networks with s edges contract in 2^{O(s/√log s)} (OpenAI Thm D.1, unrefereed) [R8].
3. **Obstruction.** No polynomial-time contraction is known for general constant-degree, bond-dimension-2 networks. Binary networks of exactly this shape encode #3-SAT [R7 Lem. 2], and by the dichotomy for #CSP with complex weights a finite signature set is poly-time contractible iff three affine or matchgate-type conditions hold, and is #P-hard otherwise [R25]. Permanents and 2D partition functions sit in the same dichotomy: a permanent is the contraction of a ring of copy tensors whose bond dimension grows with n (0-1 permanent #P-complete, Valiant 1979 — unverified today), planar Ising-type networks are easy by Pfaffian methods while the same signatures are #P-hard on general graphs (Jaeger–Vertigan–Welsh 1990 — unverified today). The poly-time cases are where fermionic signs conspire (§A4); generic gates are outside them.
4. **Open question.** Do the tensor networks of poly-size Clifford+T circuits have structure the dichotomy does not see, giving a contraction in poly(G)·2^{o(n)} for all G, or in poly time?
5. **Status. OO**, on the same ladder as A1.

### A3. Stabilizer rank, low magic, matching parentheses, magic monotones

1. **Idea.** Gottesman–Knill makes Clifford circuits poly-time [R26]; write the non-Clifford resources as low-rank sums of stabilizer states and pay exponentially in the "magic" (for example T-count).
2. **Strongest results.** Bravyi–Gosset: probability of a fixed output string in poly(n,m) + 2^{0.5t}·t³ and sampling in poly(n,m) + 2^{0.23t}·t³w³, with t the T-count [R27]. Bravyi et al. 2019: a theory of exact and approximate stabilizer rank, sum-over-Cliffords, a "matching parentheses" preprocessing trick, and magic monotones built from Pauli rank; 40–50 qubits with more than 60 non-Clifford gates [R28]. Circuits with t non-Clifford gates: exp(O(t)) [R7 §5].
3. **Obstruction.** The cost is exponential in T-count and generic BQP circuits have polynomially many T gates. The amplitude of a t-T circuit is the overlap of a product state with a t-qubit stabilizer state, but an arbitrary stabilizer state needs Ω(t²) gates to synthesize, so the sub-exponential counting results do not give sub-exponential-in-t simulation [R7 §5]. Random Clifford+T circuits above a linear T threshold, random Ising chains and explicit hypergraph states require exponential bond dimension for stabilizer tensor networks [R33].
4. **Open question.** Is the *decision* amplitude of a poly-size Clifford+T circuit computable in poly time? A sum-over-Cliffords with polynomially many terms for generic circuits would be exactly P = BQP.
5. **Status. OO.**

### A4. Restricted models: where simulation is a theorem and where hardness is conditional

* **Simulable.** Clifford circuits [R26]. Matchgates and non-interacting fermions: Valiant (STOC 2001), Knill, Terhal–DiVincenzo (amplitudes from the covariance matrices of fermionic Gaussian states; simulation survives gates conditioned on computational-basis measurement outcomes on other modes) and Bravyi's Gaussian Grassmann representation [R30].
* **Likely hard.** IQP (commuting) circuits: post-IQP = PP; efficient classical sampling even to 41% multiplicative error collapses PH to its third level; distributions from O(log n) measured lines are easy [R31]. Approximate simulation of IQP is hard on average under two conjectures (the complex-temperature Ising partition function for random instances; zeros of random low-degree polynomials) [R31]. Sparse IQP in depth O(√n·log n) is likely hard, although constant final noise makes anticoncentrated IQP distributions easy to sample [R31].
* **Contextuality.** I could not find a "Bremner–Montanaro–Owen 2016" paper; the 2016 paper is Bremner–Montanaro–Shepherd [R31]. The verified contextuality results are resource statements, not simulations: non-adaptive measurement-based computation of a non-linear Boolean function violates multipartite Bell inequalities [R32]; measurement-based computations of a non-linear Boolean function with high probability are contextual, a class that includes the discrete-log algorithm [R32]; contextuality is equivalent to universality via magic-state distillation [R32]; contextuality forces classical memory quadratic in the qubit number for the qubit stabilizer subtheory, the Gottesman–Knill scaling [R32].
* **Status.** Boundary results. They mark where simulation is possible; a proof of P = BQP must explain why the magic gates collapse, not just Clifford and matchgate circuits.

## B. Quantum-inspired dequantization

1. **Idea.** Quantum algorithms that rely on QRAM state preparation plus amplitude estimation on low-rank or sparse data have classical analogues given ℓ²-norm sampling access to the input.
2. **Strongest results.** Tang's recommendation-system algorithm runs in poly(k)·log(mn), "only polynomially slower than the quantum algorithm" [R35]. Her PCA and clustering analogues suggest "the exponential speedups of their quantum counterparts are simply an artifact of state preparation assumptions" [R35]. Gilyén–Lloyd–Tang dequantize low-rank regression through an approximate singular value decomposition, and since many quantum algorithms are singular-value transformations "more low-rank quantum algorithms can be effectively 'dequantised'" [R35]. (Attribution note: the regression paper is Gilyén–Lloyd–Tang; "Gilyén–Su–Low–Wu 2019" matches "Quantum-inspired algorithms for multivariate extremal estimation" by Gilyén–Su–Low–*Wiebe*; its identifier is unverified today.) **2026:** the quartic gap between quantum (Õ(ρ)) and dequantized (Õ(ρ⁴)) linear-algebra algorithms is tight in the worst case [R36]; the guided Local Hamiltonian problem is dequantized when the ground state has polynomially bounded ℓ₁-norm [R36].
3. **Obstruction.** Dequantization needs a low-rank or sampled object as the answer and classical sampling access to the input. Shor-type and hidden-subgroup algorithms have neither: the input is a group-action oracle (or an integer N) and the answer is a global periodicity read off the Fourier transform of a distribution over 2^n points. No low-rank matrix encodes the period in its singular vectors. No dequantization of Shor, of the general hidden subgroup problem, or of Grover search is known, and dequantizing general BQP *is* P = BQP. The black-box search analogue of Aaronson–Ambainis is false (Yamakawa–Zhandry: an NP search problem in BQP ∖ BPP relative to a random oracle) [R17].
4. **Open question.** Is there a poly-time classical period-finding algorithm, equivalently (up to classical reductions, unverified today) factoring in P, with ℓ²-sampling access to f(x) = a^x mod N?
5. **Status. OO**, with no next step beyond "find the algorithm".

## C. Collapse routes through other conjectures

1. **Idea.** Deduce P = BQP from a classical collapse.
2. **Known relationships.**
   * P = PSPACE ⇒ P = BQP, and P = PP ⇒ P = BQP (BQP ⊆ PP; PostBQP = PP) [R37]. These are presumably stronger: an oracle exists with P = BQP and an infinite PH [R20], and one with BQP = P^#P and an infinite PH [R21].
   * **P = NP ⇒ P = BQP? Unknown, and it could not relativize**: there is an oracle with P = NP ≠ BQP = P^#P [R21]. If BQP ⊆ AM then P = NP would imply P = BQP relativizingly, but BQP ⊆ AM is refuted relativized by Raz–Tal [R18, R21]. Under P = NP, BPP^NP = BPP, so P = NP together with "BQP ⊆ BPP^NP" and P = BPP would suffice; but BQP ⊆ BPP^NP is unknown and would place BQP in PH, against the relativized evidence [R7, R18].
   * **P = BPP ⇒ P = BQP? No consequence known.** P = BQP ⇔ (BQP ⊆ BPP and P = BPP); derandomization alone leaves BQP ⊆ BPP untouched. Fortnow–Rogers: if P = BQP relative to a random oracle then BQP = BPP unrelativized [R20].
   * P ≠ BQP would imply P ≠ PSPACE and P ≠ PP.
3. **Obstruction.** Each route asks for a theorem at least as hard as the target. The only collapse with a known useful consequence is P = P^#P, which makes the Aaronson–Ambainis simulator time-efficient (BQP^A ⊆ AvgP^A for a random oracle A) [R15 Thm 3.5, restated in R4].
4. **Open question.** None specific; these are the classical open problems.
5. **Status. RX as an easier path; OO as a restatement.**

## D. Physics routes

`Machine.BQP ⊆ Machine.P` is a statement about a formal model. No experiment or interpretation can prove it; physics can at most supply an algorithm. I grade each route as a proof method and as a source of algorithms.

* **Bohmian mechanics.** Particle positions are definite; velocities come from the guiding equation v = J/ρ with ψ obeying Schrödinger's equation. Bohmian mechanics "is empirically equivalent to orthodox quantum theory" and "accounts for all of the phenomena governed by nonrelativistic quantum mechanics, … and quantum computing"; the guiding waves "propagate not in three-dimensional physical space but in an abstract, higher-dimensional configuration space" [R40]. Outcome statistics are |ψ|² on configuration space, so computing them means computing the exponential object. A poly-time classical simulation would need |ψ|² statistics without ψ, which is P = BQP itself. **Proof method: RX** (the theory predicts that quantum computers work). **Algorithms: UX.**
* **'t Hooft's cellular-automaton interpretation and superdeterminism.** Nature is classical at its core and quantum mechanics is a calculus for it [R39]. In principle an automaton *is* a classical computer, so the interpretation could host a poly-time simulation. It would require an explicit automaton reproducing the devices and a derivation of outcome statistics from automaton states. 't Hooft's own statement concedes the gap: quantum computers "will not be able to function better than a classical computer … scaled down to one per Planckian volume element", so factoring numbers with millions of digits "will not be possible – unless fundamentally improved classical algorithms turn out to exist" [R39 §5.8]. Bell violations are absorbed by violating statistical independence; Hossenfelder and Palmer call superdeterminism "a promising approach" and propose tests [R39], while Aaronson calls it "empirically sterile and pointless; it can never make any new predictions whatsoever" and notes that 't Hooft's quantum-computing prediction does not follow from his own proposal [R39]. No automaton for an interacting quantum field theory is exhibited. **Proof method: RX. Algorithms: UX, and by its author's account dependent on a classical algorithm.**
* **Objective collapse (GRW, CSL, Diósi–Penrose).** These models add nonlinear stochastic terms to Schrödinger evolution [R41]. They would not simulate BQP classically; they would show that scalable quantum computation is physically unavailable, which still would not prove `BQP ⊆ P`. Blocking quantum computers requires collapse at device scale. Parameter-free Diósi–Penrose is ruled out by the Gran Sasso radiation test [R41]. Non-interferometric bounds reach λ < 2.0×10⁻¹⁰ s⁻¹ at r_C = 10⁻⁷ m, "which covers completely the values suggested by Adler"; interferometric bounds at r_C = 10⁻⁷ m are far weaker (λ < 10⁻⁷ s⁻¹) [R41]. GRW's original rate (about 10⁻¹⁶ s⁻¹; unverified against the 1986 paper) is not excluded. On the other side, surface-code memory runs below threshold on 101 qubits at 0.143% logical error per cycle [R43], and a 65-qubit out-of-time-order correlator experiment was reported in *Nature* (Oct 2025) as a verifiable speed-up over a leading supercomputer (secondary sources) [R43]. **Proof method: RX (category error). Algorithms: UX.**
* **Hidden variables and loophole-free Bell tests.** Three 2015 experiments closed the detection and locality loopholes together [R42]; cosmic-setting tests push the freedom-of-choice boundary back about 600 years (Milky Way stars) and 7.8 Gyr (quasars) [R42]. These rule out local hidden-variable models with measurement independence. They say nothing about computational efficiency: the surviving ontologies are nonlocal (Bohm) or superdeterministic ('t Hooft), neither with a poly-time simulation, and simulating correlations with unrestricted communication is trivial. **Status: not a route; a constraint on interpretations only.**

## E. Structure of amplitudes: what is left after Aaronson–Ambainis fell

1. **Idea.** The acceptance probability of a T-query quantum algorithm is a degree-≤2T polynomial p: {0,1}^N → [0,1]. If every bounded low-degree polynomial of variance ε has a variable of influence (ε/d)^{O(1)}, a classical algorithm that queries the most influential variable and recurses simulates the quantum algorithm on most inputs [R15].
2. **Strongest results.** Turturean (6 Nov 2026): Inf_j(f) ≥ (√15/500π⁴)·Var(f)^{5/2}/d⁶, that is (ε/d)^7 in the original normalization; a deterministic classical simulator with at most (4T)^8 ε⁻¹⁴ δ⁻⁸ queries approximates the acceptance probability to within ε on all but a δ fraction of inputs; all three consequences of [AA14 Thm 1.8] hold [R4]. The proof is formalized in Lean 4 with no added axiom and replayed through two independent kernels according to the repository README [R4]; the independent tracker reports "No refereed assessment" and "build not rerun here" [R14]. An exposition by Blanc, Docter, Strassle and Tan reproduces it with weaker exponents (Var⁸/d¹²) [R5]. Huffstutler, Miloschewsky and Podder give a short proof through a completion framework that re-derives the needed certificate inequality: a partial Boolean function on a δ-fraction of inputs with quantum query complexity Q is computed classically on a 1−ε fraction of its domain with O(Q⁶/(εδ)²) queries [R6]. For total functions the polynomial relation D(f) ≤ O(Q(f)^6) goes back to 1998 [R16]. Parallel algorithms: every t-query, d-round quantum algorithm is simulated on most inputs with t^{O(d²)} classical queries, later t^{O(d)} [R10]; Liu and Mutreja prove the massively parallel, constant-round and bounded-prefix cases independently [R11]. On 3 Dec 2026 Cakan, Khurana and Tomer derived the strong query-weight conjecture of [R10] from the (5/2, 6) exponent bound, improving the simulator to O(q¹⁸ ε⁻¹⁰ log^{7/2}(1/δ)) queries and ruling out public-key encryption with classical keys in the quantum random oracle model [R12]. The conclusion extends to other natural input distributions: the conjecture under fixed-bias product measures and under fixed-weight slices is equivalent to the uniform one [R13].
3. **Obstructions, and what remains.**
   * **Average case, not worst case.** The simulator errs on a δ fraction of inputs and nothing controls which. For a language this leaves exponentially many possibly hard instances.
   * **Query-efficient is not time-efficient.** "The simulation conjecture alone does not imply" heuristic simulation relative to a random oracle: "it does not guarantee that this approximator can be implemented using only poly(n) classical time steps" [R10 §4]. The Aaronson–Ambainis algorithmic regularity lemma needs P = P^#P (their influence-finding subroutine is in NP^#P); the query-weight subroutine of [R10] is in PromiseBQP [R10 §4]. The simulator is a polynomial-size decision tree that no one knows how to build in poly time.
   * **The subroutine is probably itself BQP-hard (my observation, unverified).** Given a circuit C and an input x₀, build a one-bit circuit D that runs C on x₀ when the bit is 0 and accepts with fixed probability s when it is 1. Then Inf₁[p_D] = (p_C(x₀) − s)²/4. A ±ε estimate of the influence gives |p_C(x₀) − s| to O(√ε), and two choices of s (1/3 and 2/3) decide a BQP promise problem. The same trick applies to query weights (query a bit only conditioned on C accepting). If this holds, a classical poly-time influence or weight estimator would give P = BQP directly, and "make the simulator time-efficient" is not an independent route.
   * **Search and sampling are out of reach.** Yamakawa–Zhandry [R17]; IQP sampling [R31]. The theorem concerns acceptance probabilities of decision problems only [R14].
   * **The random-oracle question is now as hard as the real one.** If BQP ⊄ HeurP relative to a random oracle then PromiseBPP ≠ PromiseBQP, now unconditional [R5 Claim 1.1]; if PromiseBPP = PromiseBQP then PromiseBQP^O ⊆ PromiseHeurBPP^O with probability 1 [R4, R10 Thm 11]; for polylog-depth quantum circuits the random-oracle separation holds iff the unrelativized one does [R10 Thm 3]. Black-box evidence is unavailable in either direction.
   * **No approximate-degree barrier.** For total functions, approximate degree and quantum query complexity are polynomially related and P contains functions of linear approximate degree (Majority; Paturi 1992, unverified today), so degree cannot separate P from BQP at the class level. The obstruction is uniformity and time.
   * **Open parameters.** Whether the variance exponent 2 is achievable [R4 §9.5].
4. **Open question.** Is there a poly-time classical algorithm realizing the simulator (finding a high-influence or high-query-weight variable of a circuit's acceptance polynomial), and is there a worst-case-to-average-case reduction for a PromiseBQP-complete problem?
5. **Status. OO.** The query-level heuristic simulation is a theorem; the time gap and the worst-case gap are open; their black-box versions are RX; the time gap is probably equivalent to the target.

## F. Other results that shape the map

* **Oracle landscape (2022).** NP^BQP ⊄ BQP^PH relative to an oracle; an oracle with P = NP but BQP ≠ QCMA; one with BQP = P^#P and infinite PH; one with P = NP ≠ BQP = P^#P [R21]. **2026:** a classical oracle with P = NP, BQP = PSPACE and proofs of quantumness [R38]; if UP ⊄ BQP then NP^O ∩ coNP^O ⊄ BQP^O with probability 1 [R38]. No relativizing argument can derive P = BQP from P = NP, and none can settle the standing of BQP toward NP ∩ coNP either.
* **Low depth.** Shor's algorithm needs only polylog-depth quantum circuits plus classical poly-time pre- and post-processing; factoring ∈ ZPP^BQNC [R44]. Yet random-oracle evidence of advantage for QNC itself already requires the unrelativized separation [R10 Thm 3], so low depth helps neither side.
* **Sampling-based hardness** (linear optics [R45], IQP and random circuits [R31]) is evidence against efficient classical *sampling*, not against P = BQP.
* **Claimed proofs.** Nothing on arXiv. The Lean proof of PostBQP = PP merged on 27 Nov 2026 is Aaronson's 2004 theorem [R3, R37]. Aaronson on the factoring rumors: "a rumor is a rumor is a rumor, and the parts that I'm 'virtually certain' about fall well short of Factoring in P" [R1].
* **Stabilizer tensor networks** require exponential bond dimension for generic circuits [R33]; the dequantization gap is tight even for linear algebra [R36].

## Ranking

| Rank | Route | (i) Not rigorously excluded | (ii) Plausibility per experts | (iii) Concreteness of next step |
|---|---|---|---|---|
| 1 | A1 Counting-exponent ladder | Yes | Low: "without substantially changing the landscape" [R7]; rests on unrefereed preprints [R8]; the only route where 2026 results moved the exponent for general circuits | High: explicit implication to formalize, explicit exponent target |
| 2 | E Post-Aaronson–Ambainis gaps (time, worst case) | Yes; black-box versions RX | Low to moderate. A natural next theorem, but [R10] shows the random-oracle form is as hard as the unrelativized one; the time gap is probably BQP-hard (§E) | High: one formal hardness question, one computation |
| 3 | B Dequantization of Shor-type problems | Yes | Low for hidden-subgroup problems; the quartic gap is already tight on its home ground [R36] | Low: no candidate technique |
| 4 | A2 Tensor networks | Yes | Low (same ladder as A1) | Medium |
| 5 | A3 Stabilizer rank and magic | Yes | Low: exponential bond dimension for generic circuits [R33] | Medium |
| 6 | C Collapse routes | Reductions to harder problems | Very low | Low |
| 7 | D Physics | RX as proof methods | Very low; its own proponents supply no algorithm [R39, R40] | None |

## Shortlist and proposed WS-E experiments

### WS-E-1 (Route E, time gap): is the simulator's subroutine BQP-hard?

**Question.** Let p_C(x) be the acceptance probability of Clifford+T circuit C on classical input x and Inf_i = E_x[(p_C(x) − p_C(x ⊕ e_i))²]/4. Is additive estimation of Inf_i to ±1/poly BQP-hard under poly-time Turing reductions?
**Method (formal).** (a) Prove INFLUENCE-EST ∈ BQP: Inf_i = ½(E_x[p(x)²] − E_x[p(x)p(x ⊕ e_i)]), and each term is the acceptance probability of an explicit poly-size circuit on two coherent copies of x, estimated by amplitude estimation. (b) Verify or refute the one-bit reduction of §E in Lean, in the program's machine model, with axiom audit.
**Outcome A (reduction holds).** "Classical poly-time influence estimation ⇒ BQP ⊆ P" becomes a machine-checked equivalent formulation of the goal. Route E's time gap is then not an independent route; log it as closed and keep the formulation as an alternative Lean target.
**Outcome B (reduction fails).** Find the obstruction and classify INFLUENCE-EST (BPP? BPP^NP?). Then BQP ⊆ HeurP becomes an independent, open target; proceed to WS-E-3.
**Kill criterion for E as an independent route.** Outcome A. **Success criterion for the program.** A clean Lean theorem either way; this is a cheap, decisive experiment.

### WS-E-2 (Route A1, ladder): what must #SAT reach, and how far are circuit instances from it?

**Question.** Exactly which improvement to #k-SAT places BQP inside quasi-polynomial time, and how do circuit-derived instances scale in practice?
**Formal half.** Prove in Lean: if #3-SAT on v variables is decidable in 2^{(log v)^{O(1)}} time then BQP ⊆ QP, via the eight-count decomposition [R7 Lem. 1–3, Thm 4]. By [R7] Prop. 5 the reduction is polynomial for fixed gate sets, so the rung should hold; its value is a machine-checked statement of the distance the ladder must cover. *Kill for this rung:* a hidden exponential (query count or precision) appears on formalization.
**Computational half.** Build the eight binary networks of [R7] Lem. 3 for random Clifford+T circuits, QFT circuits and Shor-type factoring circuits; record variable count, clause-graph degree and treewidth; run a state-of-the-art #SAT solver for n = 10…40 and fit the exponent in n.
**Success.** A circuit family containing Shor's algorithm whose counting instances have provably smaller treewidth than Θ(n + G), giving sub-exponential simulation for a class that matters; or a proved improvement of the contraction exponent beyond 2^{O(s/√log s)} on circuit-derived networks.
**Kill (for the route as "sub-exponential counting suffices").** Treewidth and variable count equal Θ(n + G) for every family tested, and solver time is 2^{Ω(n)} once G = n^{1+Ω(1)}. The route then survives only as the quasi-polynomial #SAT conjecture.

### WS-E-3 (Route E, worst-case gap): structure of the bad inputs

**Question.** For a BQP problem, are the inputs on which the heuristic simulator errs a structured set admitting a poly-time repair, or a random fraction?
**Method (computational).** Compute the bad-input sets exactly for n ≤ 16 for the decision version of period finding and for Forrelation. Test invariance under relabelings x ↦ x ⊕ r and under input permutations. Search for a poly-time statistic of the input (for example single-bit influences) that predicts badness.
**Success.** A statistic predicting bad inputs with false-negative rate at most 1/poly(n), confirmed on larger n by sampling: a candidate worst-case-to-average-case reduction.
**Kill.** Bad inputs are indistinguishable from uniform under every relabeling and no poly-time statistic separates them. Then the simulator cannot be upgraded by local repair, the gap must be bridged otherwise, and relativizing bridges are already excluded [R15, R18].

## References (fetched 2026-12-04 unless marked)

- [R1] S. Aaronson, blog "I've been drinking wine in my kitchen", 24 Nov 2026, comment 23 with added note. https://scottaaronson.blog/?p=10362
- [R2] S. Aaronson, blog "HOLY SHIT…", 25 Nov 2026 (?p=10379, comment 232) and "Every call", 27 Nov 2026 (?p=10387, comment 13).
- [R3] DailyAI, 4 Dec 2026, "Viral rumour says OpenAI proved P=BQP"; AppleScoop, 29 Nov 2026, "P = BQP rumor: what it would mean for quantum computers"; vibemathlab explainer, 27–29 Nov 2026; T. Kathuria, X posts 26 Nov 2026 as quoted there (secondary sources; Kathuria's posts also seen via a search mirror).
- [R4] D. Turturean, "A proof of the Aaronson–Ambainis conjecture", arXiv:2611.09773 (`src/turturean.txt`); repo github.com/physical-superintelligence/aaronson-ambainis (README).
- [R5] G. Blanc, J. Docter, C. Strassle, L.-Y. Tan, "Proof of the Aaronson–Ambainis Conjecture: An Exposition", arXiv:2611.11626 (`src/bdst.txt`).
- [R6] T. Huffstutler, D. Miloschewsky, S. Podder, "A short proof of the Aaronson–Ambainis Conjecture via the completion framework", arXiv:2611.12795 (`src/hmp.txt`).
- [R7] K. Meichanetzidis, T. Laakkonen, R. Yeung, M. Benedetti, H. Buhrman, "Implications of Sub-Exponential Counting for Quantum Advantage", arXiv:2611.41566 (`src/mlbyb.txt`).
- [R8] OpenAI, "The Exponential Time Hypothesis is False" (ms. 17 Oct 2026, rev. 25 Oct 2026); Claude (Anthropic), "A 2^{o(n)} Time Algorithm for 3-SAT", hexagon:2610.00577v1; W. DeMeo, "The ETH refutation and its impact" (29 Oct 2026); Stanford Tech Review (28 Oct 2026).
- [R9] A. Gheorghiu, A. Gupte, "Subexponential-Time Classical Sampling of Quantum Circuits from Not ETH", hexagon:2611.01287v1.
- [R10] G. Blanc, J. Docter, C. Strassle, L.-Y. Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158, FOCS 2026 (§2.3, §4, Thms 2, 3, 11).
- [R11] Q. Liu, S. Mutreja, "Parallel Quantum Advantage with Limited Adaptivity Requires Structure", arXiv:2608.20297.
- [R12] A. Cakan, D. Khurana, K. Tomer, "Impossibility of PKE from Quantum Random Oracles via a Strong Aaronson-Ambainis Simulation Theorem", arXiv:2612.06198.
- [R13] U. Girish, K. Mittal, B. Nehoran, R. Raz, "Distributional Variants of the Aaronson–Ambainis Conjecture", arXiv:2609.35327.
- [R14] Open Quantum Problems, entry A11, openquantumproblems.com/p/A11.
- [R15] S. Aaronson, A. Ambainis, "The Need for Structure in Quantum Speedups", arXiv:0911.0996, Theory of Computing 10 (2014).
- [R16] R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, "Quantum lower bounds by polynomials", arXiv:quant-ph/9802049, J. ACM 48 (2001).
- [R17] T. Yamakawa, M. Zhandry, "Verifiable Quantum Advantage without Structure", arXiv:2204.02063, FOCS 2022, J. ACM 2024.
- [R18] R. Raz, A. Tal, "Oracle Separation of BQP and PH", STOC 2019 (`src/raz-tal.txt`).
- [R19] E. Bernstein, U. Vazirani, SIAM J. Comput. 26 (1997) 1411; C. Bennett, E. Bernstein, G. Brassard, U. Vazirani, arXiv:quant-ph/9701001; D. Simon, FOCS 1994; P. Shor, FOCS 1994 (the last two as cited in [R18], [R7]).
- [R20] L. Fortnow, J. Rogers, "Complexity limitations on quantum computation", arXiv:cs/9811023, JCSS 59 (1999) 240.
- [R21] S. Aaronson, D. Ingram, W. Kretschmer, "The Acrobatics of BQP", arXiv:2111.10409, CCC 2022.
- [R22] S. Aaronson, A. Wigderson, "Algebrization: A New Barrier in Complexity Theory", ACM TOCT 1(2), 2009 (`src/aw08b.txt`, Thm 5.11).
- [R23] I. Markov, Y. Shi, arXiv:quant-ph/0511069, SIAM J. Comput. 38 (2008) 963.
- [R24] C. Dawson et al., arXiv:quant-ph/0408129, QIC 5 (2005) 102; A. Montanaro, arXiv:1607.08473, J. Phys. A 50 (2017) 084002.
- [R25] J.-Y. Cai, X. Chen, "Complexity of Counting CSP with Complex Weights", arXiv:1111.2384.
- [R26] D. Gottesman, "The Heisenberg Representation of Quantum Computers", arXiv:quant-ph/9807006.
- [R27] S. Bravyi, D. Gosset, arXiv:1601.07601, PRL 116 (2016) 250501.
- [R28] S. Bravyi, D. Browne, P. Calpin, E. Campbell, D. Gosset, M. Howard, arXiv:1808.00128, Quantum 3 (2019) 181.
- [R29] M. Van den Nest, arXiv:0811.0898, QIC 10 (2010) 258.
- [R30] E. Knill, arXiv:quant-ph/0108033; B. Terhal, D. DiVincenzo, arXiv:quant-ph/0108010, PRA 65 (2002) 032325; S. Bravyi, arXiv:quant-ph/0404180, QIC 5 (2005) 216; L. Valiant, STOC 2001 (as cited there).
- [R31] M. Bremner, R. Jozsa, D. Shepherd, arXiv:1005.1407, Proc. R. Soc. A 467 (2011) 459; M. Bremner, A. Montanaro, D. Shepherd, arXiv:1504.07999, PRL 117 (2016) 080501, and arXiv:1610.01808, Quantum 1 (2017) 8.
- [R32] M. Hoban, E. Campbell, K. Loukopoulos, D. Browne, arXiv:1009.5213, NJP 13 (2011) 023014; R. Raussendorf, arXiv:0907.5449, PRA 88 (2013) 022322; M. Howard, J. Wallman, V. Veitch, J. Emerson, arXiv:1401.4174, Nature 510 (2014) 351; A. Karanjai, J. Wallman, S. Bartlett, arXiv:1802.07744.
- [R33] Y. Shao, Z. Chen, Y. Lu, S. Cheng, Z.-W. Liu, "Stabilizer tensor networks: advantages and limitations", arXiv:2612.05603.
- [R34] C. Zhang, X. Tan, R. Kothari, D. Gosset, C. Gidney, "Quantum circuit compilation with constant overhead", arXiv:2609.39092.
- [R35] E. Tang, arXiv:1807.04271 (STOC 2019) and arXiv:1811.00414 (PRL 127, 2021, 060503); A. Gilyén, S. Lloyd, E. Tang, arXiv:1811.04909.
- [R36] S. Chakrabarti, D. Herman, J. Kim, G. Ozgul, arXiv:2610.42069; S. Chandra, D. Wang, C. Zhang, arXiv:2610.05627.
- [R37] S. Aaronson, "Quantum Computing, Postselection, and Probabilistic Polynomial-Time", arXiv:quant-ph/0412187.
- [R38] E. Goldin, A. Lombardi, T. Morimae, arXiv:2611.05303; X. Liang, T. Yamakawa, C. Yung, arXiv:2611.07413.
- [R39] G. 't Hooft, "The Cellular Automaton Interpretation of Quantum Mechanics", arXiv:1405.1548, §5.8; S. Aaronson, blog comments 12 and 17 (May 2020, ?p=4786) and 135 (Nov 2019, ?p=4400); S. Hossenfelder, T. Palmer, arXiv:1912.06462, Front. Phys. 8 (2020) 139.
- [R40] S. Goldstein, "Bohmian Mechanics", Stanford Encyclopedia of Philosophy.
- [R41] A. Bassi, K. Lochan, S. Satin, T. Singh, H. Ulbricht, arXiv:1204.4325, RMP 85 (2013) 471; S. Donadi et al., arXiv:2111.13490, Nature Physics 17 (2021) 74; M. Carlesso, S. Donadi, arXiv:2508.18822.
- [R42] B. Hensen et al., arXiv:1508.05949, Nature 526 (2015) 682; M. Giustina et al., arXiv:1511.03190, PRL 115 (2015) 250401; L. Shalm et al., arXiv:1511.03189, PRL 115 (2015) 250402; J. Handsteiner et al., arXiv:1611.06985, PRL 118 (2017) 060401; D. Rauch et al., arXiv:1808.05966, PRL 121 (2018) 080403.
- [R43] A. Acharya et al. (Google Quantum AI), arXiv:2408.13687, Nature 638 (2025) 920; Google Research blog "A verifiable quantum advantage" (Oct 2025, secondary).
- [R44] R. Cleve, J. Watrous, "Fast parallel circuits for the quantum Fourier transform", arXiv:quant-ph/0006004.
- [R45] S. Aaronson, A. Arkhipov, "The Computational Complexity of Linear Optics", arXiv:1011.3245.
- [AA14] = [R15]; [FR99] = [R20]. Not re-fetched today (standard references): Baker–Gill–Solovay 1972; Bennett–Gill 1981; Toda 1991; Valiant 1979; Jaeger–Vertigan–Welsh 1990; Paturi 1992; Lovett–Zhang, "Fractional certificates for bounded functions" (ITCS 2023, cited in [R5]; arXiv record not found today).
