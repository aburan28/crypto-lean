# Audit of publicly claimed proofs that BQP ⊆ P (P = BQP)

**Prepared:** 2026-12-04
**Prepared by:** autonomous subagent audit (web research only; no documents were obtained that are not publicly linked below)
**Scope:** public claims, 1994–2026, with emphasis on 2025–2026

**How to read the evidence labels**

| Label | Meaning |
| --- | --- |
| **[F]** | I fetched and read the primary text (full or in part) at the linked URL |
| **[M]** | I saw the text only through a mirror of a social-media post or through a secondary source quoting it |
| **[S]** | I saw only a search-result snippet of the item |
| **UNVERIFIED** | Reported somewhere but I could not confirm it |

Short quotations are verbatim from the fetched (or quoted) text. My own analysis is labelled **Audit**. Nothing below was fabricated; anything I could not check is marked.

---

## 0. Verdict

1. **No formal written claim of a proof that P = BQP, that BQP ⊆ BPP, or that universal quantum circuits can be simulated classically in polynomial time exists on the public record that I could find** (arXiv, viXra listings, blogs, mirrors of X, press), as of 2026-12-04. Three independent trackers reach the same conclusion for their own dates: vibemathlab (written Nov 27, updated Nov 29), AppleScoop (Nov 29), uslab.ai (Dec 2) [F]. A fourth (KetQat, updated Dec 1) lists the separation as open [S].

2. **The Nov 2026 "proven at MIT" item is a rumor with no artifact and no named claimant.** The on-record sources closest to it — Kathuria, Miers, Glazer, Aaronson, Yuen — all describe it as unsubstantiated, distorted, or hypothetical. The MIT event was a closed lattice-cryptanalysis workshop ("Lattice Frontier", 16–17 Nov 2026). The result that surfaced from it on Nov 30 was a *quantum* algorithm (Anthropic's "galactic quasi-polynomial" algorithm for module lattices), which is evidence in the opposite direction from P = BQP.

3. **The most substantive written claims that come close to "BQP ⊆ P" are two papers plus one cluster of assertions:**
   - **(A) Palmer, "Rational Quantum Mechanics" (arXiv:2510.02877, v3 Feb 2026, "Accepted to appear in PNAS")** — predicts that the exponential advantage of Shor-type algorithms "will have saturated at 1,000 perfect qubits". It is a proposed modification of quantum mechanics, not a proof about quantum mechanics. It supplies no classical simulation and, even if true, would leave the complexity class BQP untouched.
   - **(B) Johansson–Larsson, "Efficient classical simulation of the Deutsch-Jozsa and Simon's algorithms" (arXiv:1508.05027, *Quantum Inf. Process.* 16:233, 2017)** — concludes that "relative to the oracle, Simon's problem actually lies within P". The authors themselves state that Simon's lower-bound theorem "does not apply" because their oracle "is not a map from n classical bits to n classical bits". The paper changes the oracle, not the state of knowledge about P vs BQP.
   - **(C) Dec 4, 2026 public assertions** by Elon Musk ("If we're in a simulation, quantum computing won't be better than conventional computing") and Martin Shkreli ("galactic" P=BQP plus a "PRACTICAL BREAK" of P-256). No argument or document exists for either.
   None is a proof. (A) replaces quantum mechanics rather than simulating it, (B) silently swaps in a more informative oracle, and (C) has no content to audit.

4. **Dyakonov and Levin wrote arguments, not proofs.** Both argue the *physical infeasibility* of quantum computers (Boaz Barak's "Skepticland"), not BQP ⊆ BPP ("Classicatopia"). Levin ends his essay "fully committed to the Polynomial Overhead Church–Turing Thesis" — a thesis — and writes: "the reasons why QC must fail are by no means clear; they merit thorough investigation."

5. **The real results of that week do not touch P vs BQP.** Turturean's proof of the Aaronson–Ambainis conjecture (arXiv:2611.09773) yields classical simulation of quantum *query* algorithms *on most inputs*, in the *query* model. Meichanetzidis et al. (arXiv:2611.41566) obtain sub-exponential simulation only when the gate count is o(n·√log n) and state that "This bound on G clearly does not contain all polynomial-sized circuits". cslib-frontier's Nov 27 merge is a Lean check of PostBQP = PP, a 2004 theorem of Aaronson's.

---

## 1. Method and search log

**Queries run (web search):** "P = BQP proven MIT November 2026 rumor"; Kathuria "not been proven at MIT"; arXiv "classical simulation of quantum circuits" "polynomial time" P=BQP 2026; viXra BQP/P (three variants, one returned HTTP 502 and was retried); vibemathlab "has anyone proved P equals BQP"; Dyakonov "quantum computing" bubble; Levin "Quantum computation, a view from the underground" / "skeptical view"; "Shor's algorithm" classical simulation polynomial time flaw; "P=BQP" OR "BQP ⊆ P" proof claimed preprint 2025 OR 2026; Henry Yuen "not all is lost"; cslib-frontier PostBQP PP Lean.

**Primary texts fetched [F]:** arXiv abstract pages 2611.09773, 2611.11626, 2611.41566 (+ full HTML), 1903.10760, quant-ph/0610117, 1405.1548, 1508.05027 (+ full HTML), 2510.02877 (+ HTML, through §6), 2201.05114; Levin's essay (cs.bu.edu); Barak's essay (Windows on Theory); Kalai's Feb 17, 2025 post; Aaronson's Nov 25, 2026 post and its comment thread (first ~540 lines, plus grep); Nature news d41586-026-03875-6; vibemathlab explainer; applescoop explainer; postcutoff entries for Nov 25 and Nov 29 and Nov 30; officechai on Musk and on Shkreli; Sulat Nov 27; viXra Quantum Physics listing and author page for Masataka Ohta; cslib-frontier manual page (via search).

**Corrections I had to make during the search (recorded so they are not repeated):**

- My first guess for Dyakonov's 2006 paper, `arXiv:quant-ph/0606016`, is **Viv Kendon's review "Decoherence in quantum walks"**, not Dyakonov [F]. Dyakonov's actual arXiv IDs are given in §6.1.
- The viXra listing snippet displayed Masataka Ohta's "Computational Complexity of Quantum Error Correction" next to the identifier `2502.0043`, but `viXra:2502.0043` is Sanjeev Saxena's "Duality Between Lines and Points" [F]. Ohta's paper is `viXra:2502.0044` per his author page [F].
- The arXiv HTML of Palmer's paper carries the internal date "August 24, 2026", which is *later* than the v3 submission date of 15 Feb 2026 shown on the abstract page [F]. I did not resolve this.
- Several sources are dated Dec 5, 2026 (officechai's Shkreli article; Sulat's page header). This is consistent with timezone rendering of Dec 4 US posts. I cite the dates the sources themselves give.

**Limits of this audit.** X could not be read directly; posts are seen through mirrors (teapawt, nitter, x.com search results) and secondary press, and are labelled [M] or [S]. I did not read Palmer's Supporting Information or companion paper, Johansson–Larsson's reference [20], the viXra PDFs, or the Anthropic/OpenAI/Anthropic lattice or #SAT manuscripts themselves. I did not verify the cslib-frontier merge commit; I rely on AppleScoop's report for it.

---

## 2. Inventory of everything found

| # | Claim | Source | Written argument? | Claims P = BQP? | Audited in |
| --- | --- | --- | --- | --- | --- |
| 1 | "P = BQP proven at MIT" (rumor), Nov 26–27, 2026 | X posts via mirrors; Aaronson's comment thread; press | **No** — no paper, no author | Yes (rumor) | §3, §5 |
| 2 | "OpenAI has disclosed a P=BQP result to US intelligence … P-256 CURVE HAS PRACTICAL BREAK" — Martin Shkreli, Dec 4, 2026 | officechai, X | No | Yes (assertion) | §5.3 |
| 3 | "If we're in a simulation, quantum computing won't be better than conventional computing" — Elon Musk, Dec 4, 2026 | officechai, X | One sentence | Implied | §5.2 |
| 4 | "I have been saying for YEARS that BQP=BPP" — blog commenter "Ben Benson", Nov 26, 2026 | Aaronson thread, comment #102 | No | Yes (assertion) | §3 |
| 5 | Palmer, *Rational Quantum Mechanics* (2025–26) | arXiv:2510.02877 | Yes (physics) | No — predicts QC advantage saturates at ~1,000 qubits | §4.1 |
| 6 | Johansson–Larsson, *Efficient classical simulation of the Deutsch-Jozsa and Simon's algorithms* (2015–18) | arXiv:1508.05027 | Yes | No — but claims Simon's problem "relative to the oracle … lies within P" | §4.2 |
| 7 | Dyakonov: QC infeasible (2001–2025) | arXiv:cond-mat/0110326, quant-ph/0610117, 1212.3562, 1903.10760; IEEE Spectrum 2018; book 2020 | Essays | No (Skepticland) | §6.1 |
| 8 | Levin, *Polynomial Time and Extravagant Models* (2003) | cs.bu.edu | Essay | No — explicitly a thesis (Skepticland) | §6.2 |
| 9 | 't Hooft, *The Cellular Automaton Interpretation of QM* (2014–15) | arXiv:1405.1548 | Book | No claim of efficient simulation in the abstract | §7.3, §8.3 |
| 10 | Alicki: thermodynamic no-go arguments (2000–2013) | via Kalai's post | Papers | No | §6 (table) |
| 11 | Kalai: noise-based argument (2016–) | via Kalai's post, Barak | Papers | No (Skepticland) | §6 (table) |
| 12 | Vischi et al., CSL limits on transmon QC (2022) | arXiv:2201.05114 | Paper | No | §6 (table) |
| 13 | Bagaturia et al., "Quantum Discreteness / Superposition / Entanglement" (viXra, Mar 2026) | viXra listing | Listing abstract only | No | §6.4 |
| 14 | Esipenko, billiard-ball/crab analogy to QEC (viXra, Mar 2026) | viXra listing | Listing abstract only | No | §6.4 |
| 15 | Ohta, "Computational Complexity of Quantum Error Correction" (viXra, Feb 2025) | viXra listing + author page | Listing abstract only | No ("quantum supremacy with QEC is denied") | §6.4 |

**Not claims of P = BQP, but often mistaken for one (checked and cleared):**

- Aharonov–Landau–Makowsky, "The quantum FFT can be classically simulated" (quant-ph/0611156) [S: abstract snippet only]. The snippet says the QFT "can in fact be simulated efficiently by classical computers"; it does not state the restriction. Browne, *Phys. Rev. A* 76, 060302(R) (2007) [S: abstract] states the restriction explicitly: "for certain product state input and for general product measurements at the output". Shor's algorithm does not satisfy it.
- Lipton–Regan–Rudra, "Simulating Special but Natural Quantum Circuits" (arXiv:1201.3306) [S: abstract]. "Any algorithm in this class that measures at most O(log n) qubits can be simulated by classical randomized polynomial time algorithms. This does not dequantize Shor's algorithm (as the latter measures n qubits)."
- Geerts et al., "Unifying and Extending Strong Simulation of Quantum Circuits" (arXiv:2610.00547) [S]. Polynomial-time *exact* amplitude computation for Clifford circuits and other parameterised classes; not universal circuits.
- Nelson et al., "A polynomial-time classical sampler for noisy quantum circuits" (arXiv:2610.00548) [S]. Requires local noise after Ω(p⁻¹ log p⁻¹) depth; not fault-tolerant circuits.
- Johansson–Larsson is the one item in this list that *does* make a P-type claim; it is audited in §4.2.

---

## 3. The Nov 2026 "MIT" rumor: trajectory audit

### 3.1 Timeline (all times as given by the source)

| Date (2026) | Actor | What was said or done | Evidence |
| --- | --- | --- | --- |
| Nov 16–17 | MIT CSAIL + ZKProof.org | Invitation-only workshop **"Lattice Frontier"**, Stata Center; organisers Boneh, Chiesa, Fenzi, Rouach; hosted by Kalai and Vaikuntanathan. Talks: "Probing Lattices with AI Models" (Peikert), "Automated Cryptanalysis of Digital Signatures" (Guha Thakurta, DeepMind), a panel on "Public Perception and Responsible (Non)Disclosure" with two NIST speakers. Day 2 had a 30-minute panel. | postcutoff Nov 29 entry [F]; Sulat [F] |
| Nov 24 | Scott Aaronson (blog comment #23 under post 10362) | "I've now heard many, many rumors that one or both labs are sitting on Factoring in P. I don't know how much to credit this." | Sulat quoting [F]; original comment not read |
| Nov 25, 1:01 pm | Scott Aaronson, post "HOLY SHIT HOLY SHIT HOLY SHIT HOLY SHIT" (p=10379) | "yes, I'm virtually certain, from multiple reliable sources, that the AI labs are now sitting on one or more bombshells in that area. **However,** until I either see details or hear directly from someone at a lab, I feel much, much less confident about the specific *nature* of those bombshells. I do not wish to be responsible for spreading unverified rumors. And I worry that exact statements of what was done may have been mangled in a game of Telephone." | [F] |
| Nov 25, 3:12 pm | Aaronson, comment #27 | On Google's new factoring manuscripts: "some big theoretical results on factoring algorithms like number field sieve … but nothing of practical relevance for cryptography." | [F] |
| Nov 25 | @kimmonismus (X) | Turned the remark into "Scott Aaronson says he's heard OpenAI or Anthropic may have found a way to factor large numbers in polynomial time" (2.63M views). | postcutoff [F] |
| Nov 25 | Igor Babuschkin (X) | "the immediate risk is a math discovery through LLMs that allows factoring in polynomial time on a classical computer." | Sulat [F] |
| Nov 25 | Andrew Curran (X) | "this rumor has persisted for about ten days, about both Anthropic and OpenAI … This would crack RSA." | Sulat [F] |
| Nov 26, 12:20 am | "Ben Benson", comment #102 | "I have been saying for YEARS that BQP=BPP, and you gave me nothing but hell for it. I think it's time that you owe me an APOLOGY" | [F] |
| Nov 26, 12:56 am | "Ali", comment #104 | "Scott, someone on twitter said there are rumors going around that BQP = P has been proven at MIT (presumably with AI ofc). It might just be an unsubstantiated rumor out of nowhere but I don't even know what to think or who to believe at this point… most of us do think BQP is not P." | [F] |
| Nov 26 | Tarun Kathuria (Google Research) (X) | "It's not been proven at MIT. They just hosted a closed doors workshop where some of this stuff (no comment on the actual results) was shared by different labs." | teapawt / nitter mirrors via search [M]; vibemathlab, AppleScoop [F] |
| Nov 26 | Kathuria | "Most who knew about it for 10 days or so were keeping quiet intentionally but some leaked some nonsense. And I think adding misinformation as has been done by many is much worse so one should at least clear that out…" | nitter mirror [M] |
| Nov 26 | Ian Miers (Univ. of Maryland) (X) | "The AI labs are rumored to have results relevant to crypto. The current rumor is P = BQP. Rumors are, of course, very unreliable." Also: an "in principle" result "covers results that need more memory than exists on Earth". | teapawt mirror [M]; vibemathlab [F] |
| Nov 26 | Elliot Glazer (X) | "I'd be shocked if a 'Factoring in P' tier result was revealed at a workshop with multiple labs present. My best guess atm is the labs revealed strong but not cataclysmic cryptography results, e.g., the rumored quantum attack on RLWE." | teapawt mirror [M] |
| Nov 26, 11:53 pm | "NextGen", comment #199, quoting Andrew Curran | "Current rumors for you Mr Toad: Factoring in P at OAI and Anth, P=BQP has been proven, ECC broken, Ring-LWE not quantum-resistant." | [F] |
| Nov 27 | Kathuria | "What is? There was a workshop at MIT and some results potentially relevant to cryptography were shared by lab members. Those results have since been distorted to claim factoring or bqp=p which got further steam when Scott Aaronson mentioned them on his blog - IMPORTANTLY he did say in the same message that he is unsure how seriously to take this or whether they've been distorted in a game of telephone. Neither he nor I am claiming these were either of the two results claimed to be proven. :)" | nitter / teapawt mirror [M] |
| Nov 26–27 | Kathuria (translation thread) | On the original Japanese post: "My translation says 'There's a rumor going around that P=BQP has been proven at MIT' as opposed to 'There's a rumor going around at MIT that P=BQP has been proven' (which is likely what was meant)". Hayashi: "Not sure how the tweet was translated, but the original Japanese says that rumors are circulating at MIT, not that P=BQP was proven at MIT." | nitter / teapawt mirror [M] — **reported, original post not seen** |
| Nov 27, 3:43 pm | Henry Yuen (Columbia) (X) | "There are rumors swirling around about bombshell results in complexity theory and cryptography: maybe quantum algorithms to break RingLWE, maybe Factoring is in P, maybe even P = BQP. Here's a short primer on the implications … TL;DR: all scenarios are pretty dramatic, but not all is lost. Even if P = BQP, it is still worth building quantum computers because of quantum crypto applications." Scenario 3: "BQP = BPP. In other words, classical computers can efficiently simulate quantum computers for decision problems." (rest truncated). "even if P = BQP, quantum computers would still give advantage for things like sensing and distributed computing." | x.com search result [S] |
| Nov 27, 4:24 pm | Aaronson, comment #232 | "whether there are fast classical simulations that remove the need for quantum simulation (e.g., whether PromiseBPP=PromiseBQP) would plausibly still remain open even after such upheavals in number theory." | [F] |
| Nov 27 | "Haider" (X) | Said P = BQP had been "PROVEN" at the workshop (~13,800 views by Nov 29). | AppleScoop [F] — **post itself not seen** |
| Nov 27 (2:35 pm PT; updated Nov 29) | Tyler Orden, vibemathlab | "As of the evening of November 27, 2026, nobody has publicly claimed a proof that P = BQP … No paper or named author has appeared, and no lab has made a statement." "I found no paper, preprint or named author claiming that P = BQP, and no statement about it from OpenAI, Anthropic, Google or MIT. A search of arXiv listings through November 23 for 2026 papers claiming that quantum computation can be simulated efficiently on ordinary computers found none." | [F] |
| Nov 26 (updated Dec 1) | *Nature* news explainer (Castelvecchi) | Reports the rumor as "algorithms … can break public-key cryptography, including RSA, in polynomial time"; "The rumours could not be confirmed". Aaronson to *Nature*: "The issue is that the idea that [the problem] was hard — because of needing exponential time — is dead." | [F] |
| Nov 27 | cslib-frontier (GitHub) | Reportedly merged a Lean proof that PostBQP = PP (555 lines, "written with OpenAI Codex assistance"). "Aaronson proved in 2004 that this equals PP … Only the machine check is new, and it says nothing about P vs BQP." | AppleScoop [F]; commit not independently verified. Note the repo's frozen manual page says of its time-class module: "The cited quantum-Turing-machine results NQP = coC_=P and PostBQP = PP are not proved by this time-class module." [S] — consistent with a merge after the manual's Nov 2 snapshot, but I did not confirm. |
| Nov 29 | — | The MIT workshop is identified as "Lattice Frontier". Commit fc671dd by Giacomo Fenzi (29 Nov, 16:33 CET) renamed the Day 2 panel from "Understanding the Anthropic results" to "Discussion". Vinod Vaikuntanathan (host): speculation is partly "blown up, others flat out wrong". | postcutoff Nov 29 entry [F]; Sulat [F] |
| Nov 29 | AppleScoop | "No one has published a proof that P equals BQP as of November 29, 2026 … No paper, Lean file or lab statement backs it." | [F] |
| Nov 30, 23:01 UTC | Anthropic | Released four lattice papers, found by "an internal research Claude model". Paper 1: "Galactic quasi-polynomial quantum algorithms for integral and module lattices". Anthropic on X: "The results do not have practical, real-world consequences for today's security systems. The main result from one paper is an algorithm that, in theory, solves some of the math problems behind two 'post-quantum' standards (ML-KEM and ML-DSA) **on quantum computers** asymptotically faster than previously-known methods." CIRG statement 1: "the scale of the new attack is galactic"; "Anthropic said it found no improvement in classical (non-quantum) attacks on any mainstream lattice cryptosystems". | postcutoff Nov 30 entry [F]; *Nature* update [F] |
| Dec 1 | KetQat open-problem page | "As of 2026-11 neither separation is known unconditionally; what is known are oracle separations, conditional separations, and unconditional separations in restricted models." | [S] |
| Dec 2 | uslab.ai | "We found no verified public proof of P=BQP." | [S] |
| Dec 4 | Guillaume Verdon (X) | A P=BQP result would "dequantize" Shor's algorithm and "explain the panic today"; the rumor "first appeared in Japanese". | officechai [F] |
| Dec 4 | Elon Musk (X) | "If we're in a simulation, quantum computing won't be better than conventional computing. That is arguably one of the best tests." | officechai [F] |
| Dec 4 (Fri) | Martin Shkreli (X, Godel Terminal headlines) | "** P-256 CURVE HAS PRACTICAL BREAK, SOURCES"; described the P=BQP algorithm as "presently galactic" and said this is "not expected to stay". | officechai [F] |
| Dec 4 | AGI Hunt | "Tarun Kathuria clarified in the attached screenshot: it has NOT been proven at MIT … The proof claim remains unverified." | [S] |

### 3.2 Audit of the rumor

**(i) There is no artifact.** No paper, preprint, Lean file, blog post, or lab statement claiming P = BQP exists. vibemathlab searched arXiv listings through Nov 23 and found none [F]; I searched arXiv/viXra/web and found none. Every instance of the claim is a social-media post or a press item about social-media posts.

**(ii) Each step of the chain strengthened the claim without adding evidence.** The ladder is:

1. Aaronson (Nov 25): labs hold "one or more bombshells" whose nature he does not know.
2. Same day, others: "Factoring in P".
3. Nov 26: "The current rumor is P = BQP" (Miers).
4. Nov 26: "P=BQP has been proven" (Curran, quoted in comment #199).
5. Nov 26: "proven **at MIT**" (comment #104).
6. Nov 27: "PROVEN" (Haider, per AppleScoop).
7. Dec 4: "OpenAI has disclosed a P=BQP result to US intelligence" + "P-256 … PRACTICAL BREAK" (Shkreli).

Step 2 does not follow from step 1 (Aaronson explicitly withheld the nature of the results). Step 3 does not follow from step 2 (factoring ∈ P would not imply P = BQP; it would only shrink the *known* evidence for a quantum advantage). Step 5 appears, per Kathuria's translation remarks [M], to be a mistranslation of "a rumor going around *at* MIT". Steps 6–7 add no source.

**(iii) The people with first-hand knowledge disclaimed it on the record.** Kathuria: "It's not been proven at MIT" and "Neither he nor I am claiming these were either of the two results claimed to be proven" [M]. Miers: "Rumors are, of course, very unreliable" [M]. Glazer predicted "strong but not cataclysmic cryptography results, e.g., the rumored quantum attack on RLWE" [M] — which is what the Nov 30 release turned out to be. Aaronson, the person whose post fueled the rumor, wrote both that he did not know the nature of the results and that "whether PromiseBPP=PromiseBQP would plausibly still remain open even after such upheavals in number theory" [F]. Yuen presented P = BQP as one of three *hypothetical* scenarios [S].

**(iv) The workshop's actual content is inconsistent with the claim.** It was a lattice-cryptanalysis workshop; its programme (per postcutoff and Sulat) lists talks on probing lattices with AI models and automated cryptanalysis of signatures, with no quantum-computing or classical-simulation talk [F]. The result released on Nov 30 is a *quantum* algorithm for module lattices, i.e., an expansion of what quantum computers can do relative to what was known, and Anthropic reports no classical improvement [F].

**(v) The Shkreli version is internally inconsistent.** officechai [F]: "An algorithm cannot easily be both 'presently galactic' and the basis of a 'practical break' of P-256." It "rest[s] on a single source"; "OpenAI has not commented publicly, and no paper, preprint or official statement supports the idea". officechai also reports a joint ONCD/NSA/CISA statement that AI-driven advances "do not pose an immediate, widespread threat to the cryptography in use today".

**(vi) What the "real proof people are mixing up with it" is not a P = BQP proof.** The cslib-frontier item is PostBQP = PP — Aaronson's theorem (quant-ph/0412187, posted 2004, *Proc. R. Soc. A* 2005) — re-proved in Lean. It places no bound on BQP beyond BQP ⊆ PP, which has been known since Adleman–DeMarrais–Huang (1997) [F: vibemathlab, KetQat].

**Conclusion for (i).** The "MIT" claim is a rumor. It has no written form, so there is no lemma to audit. It is contradicted on the record by the sources closest to it, and the event it points to concerned a different problem whose outcome was a quantum algorithm.

---

## 4. Line-by-line audits of the two written claims

### 4.1 Claim A — Tim Palmer, *Rational Quantum Mechanics: Testing Quantum Theory with Quantum Computers*

**Source.** arXiv:2510.02877 [quant-ph], v1 19 Sep 2025, v3 15 Feb 2026; abstract-page comment: "Accepted to appear in Proceedings of the National Academy of Sciences". HTML: https://arxiv.org/html/2510.02877v3 [F, through §6]. Affiliation: Department of Physics, University of Oxford.

**Exact claim (abstract).** "for any N > N_max qubit state, there is insufficient information in the N qubits (linearly growing in N) to allocate even one bit to each of all 2^{N+1}−2 continuum degrees of freedom (exponentially growing in N) associated with quantum mechanics". "it is estimated that N_max lies between about 200 and 400 for current qubit technologies, and will never exceed 1,000." "RaQM predicts that the exponential advantage of quantum algorithms which, like Shor's, require bases with maximal N-qubit superposition/entanglement, will have saturated at 1,000 perfect qubits. Hence, insofar as a classical computer will never factor a 2048-bit RSA integer, RaQM predicts that a quantum computer won't either." Significance statement: "we predict that quantum computers will never break realistic RSA-encrypted messages, for fundamental rather than practical reasons."

**Argument, step by step (numbering mine; quoted text is Palmer's).**

| Step | Palmer's statement | Location |
| --- | --- | --- |
| A1 | "a qubit state … is only mathematically defined in bases {∣1⟩,∣−1⟩} where cos²(θ/2) = m/L ∈ ℚ; φ/2π = n/L ∈ ℚ." States in bases violating this are "undefined". | Eq. (2); §2 |
| A2 | "The Schrödinger equation is not modified in RaQM, even during measurement." | Abstract |
| A3 | A qubit is "a finite length-L bit string" with a "specific but unknown permutation operator" ξ as hidden variable; "N qubits comprise N×L bits of information." | §3, Eqs. (6)–(8) |
| A4 | "the number of degrees of freedom in an N-qubit state in QM is 2^{N+1}−2, then when 2^{N+1}−2 > N×L there simply aren't enough bits to allocate even one bit to each QM degree of freedom." | Eq. (10) |
| A5 | "When L ≫ 1, (10) implies N_max ≈ log₂ L." | Eq. (11) |
| A6 | Reduction time τ* = (L−1)t*; "We now let τ* = τ_DP [Diósi–Penrose] and put t* = t_P [Planck time]. Then L is described by the simple formula L = ⌈E_P/E_G⌉." | Eqs. (14)–(16) |
| A7 | Estimates: quantum dot L ≈ 2^{212}–2^{232} → "N_max ≈ 200"; photon L ≈ 2^{302} → ≈ 300; ion L ≈ 2^{400} → ≈ 400; "lowest possible frequency" photon → "N_max ≈ 1,000". | §5 |
| A8 | "RaQM will be experimentally indistinguishable from QM … for large numbers N > N_max qubits where superposition/entanglement is restricted to a low-dimensional sub-space of the full 2^{N+1}−1 Hilbert Space dimension. On the other hand RaQM will be experimentally distinguishable from QM for N > N_max for quantum systems where superposition/entanglement is maximally distributed across the full 2^{N+1}−2 dimensions of Hilbert Space." | §6 |
| A9 | "The Quantum Fourier Transform is such an algorithm." … "the quantum circuit described in [36], implementing Shor's algorithm, needs N qubits to factor an N−1-bit semi-prime. Here N = 2,049 exceeds even our largest conceivable estimate of N_max. Hence, insofar as it is impossible to factor a 2048-bit integer (within the age of the universe) using a classical computer, RaQM predicts it will be impossible to factor such an integer with a quantum computer." | §6 |
| A10 | "RaQM does not predict that the performance of noisy qubits will saturate at 1,000 qubits" — only the logical count matters. | §6 |
| A11 | "By violating the Measurement Independent assumption in Bell's Theorem … RaQM can be shown to describe a locally realistic theory of quantum physics." | §1 |

**Audit — where it fails, and why.**

**A-(a) Category error: it is a new theory, not a theorem about the existing one.** Palmer does not exhibit a classical algorithm for anything. He proposes that quantum mechanics fails above N_max. A failure of quantum mechanics at scale would be Barak's "Skepticland" (quantum computers cannot be built), not "Classicatopia" (BQP ⊆ BPP). BQP is an asymptotic class defined by uniform circuit families; a theory that changes physics above a finite cutoff does not change the definition of BQP or prove anything about P. In fact RaQM does not even give Barak's Skepticland version, in which "there is a probabilistic Boolean circuit of size polynomial in T that computes F as well" [F: Barak]. RaQM gives no replacement computation at all: the N > N_max states are "undefined" (A1), and what the machine would output instead is not specified.

**A-(b) Step A4 conflates Hilbert-space dimension with description length.** The 2^{N+1}−2 "degrees of freedom" count the parameters of a *generic* state. A quantum computer never prepares a generic state: it applies poly(N) local gates to ∣0⟩, so every state it visits has a description of poly(N) bits (the circuit prefix). The state that enters the quantum Fourier transform in Shor's algorithm is
(1/√2ⁿ) Σ_x ∣x⟩∣aˣ mod N⟩,
which is specified by n bits and by (a, N): O(n) bits in total. At the same time its Schmidt rank across the two registers is 2ⁿ — it is "maximally entangled" by any dimension-counting measure. So Palmer's criterion in A8/A9 ("superposition/entanglement maximally distributed across the full … dimensions") is satisfied by a state with a linear-size description. Dimension and Schmidt rank are not information content. The same point applies to A3's premise: "N correlated length-L bit strings" have N×L bits *as a representation*, but the correlations that QM allows are exactly what the representation forbids; the paper gives no derivation that physical dynamics respects that restriction.

**A-(c) Steps A1 + A2 are in tension with the conclusion.** Since "the Schrödinger equation is not modified", applying the (short, local) circuit for H^{⊗ⁿ} and modular exponentiation to ∣0⟩ must produce the coset state. Palmer needs the result to be "undefined", i.e., he needs the rationality constraint to bite on the *output* of legal gates. But his own framework must then say what the apparatus does — it does not. (Small illustrations of the same tension exist already at three qubits: H·T·H∣0⟩ has |amplitude|² = (2+√2)/4 in the computational basis, an irrational number. Palmer's stated resolution is the superdeterministic one, A11, in which "exact" settings "were never under their control anyway". That is a move about Bell's theorem, not about computation.)

**A-(d) The threshold in A4 is arbitrary and the chain A5–A7 is a stack of identifications.** Why "one bit" per degree of freedom? No argument is given that quantum predictions change when a degree of freedom has fewer than one bit. L itself is obtained by equating a discrete "magnification" step with the Planck time and the total reduction time with the Diósi–Penrose time; each identification is stated as an assumption ("We now let …", "It is proposed that the discretisation of Hilbert Space in RaQM is due to gravity"). N_max ≈ 200–1,000 is therefore the output of a model, not a bound.

**A-(e) The headline conclusion rests on an empirical premise, not a theorem.** "Insofar as a classical computer will never factor a 2048-bit RSA integer" — classical hardness of factoring is unproved. Notice also that this makes the RaQM prediction fully consistent with BQP ≠ BPP for all sizes below the cutoff, and says nothing about classical algorithms above it.

**A-(f) What it would take to repair it as a complexity claim.** One would need (1) a replacement dynamics for N > N_max; (2) a proof that the replacement is classically simulable in poly(N) time; (3) a demonstration that the replacement reproduces all existing quantum experiments without superdeterministic escape hatches. Palmer provides none of these, and (3) is a research programme in physics, not a proof of P = BQP. Acceptance at a venue is not evidence for any of the steps.

**Could it be repaired?** As a *physics* proposal, it is falsifiable and the author says so ("This predicted breakdown of QM could be testable in less than 5 years"). As a claim about P vs BQP it cannot be repaired, because it is not about P vs BQP.

### 4.2 Claim B — Johansson & Larsson, *Efficient classical simulation of the Deutsch-Jozsa and Simon's algorithms*

**Source.** arXiv:1508.05027 [quant-ph], v1 20 Aug 2015, v4 5 Mar 2018; *Quantum Information Processing* 16:233 (2017). HTML: https://arxiv.org/html/1508.05027v4 [F, full text].

**Exact claim (abstract).** "we present a framework that can simulate both quantum algorithms efficiently, solving the Deutsch-Jozsa problem with probability 1 using only one oracle query, and Simon's problem using linearly many oracle queries … The presented simulation framework is in turn efficiently simulatable in a classical probabilistic Turing machine. This shows that the Deutsch-Jozsa and Simon's problem do not require any genuinely quantum resources." Conclusions: "the Deutsch-Jozsa and Simon's algorithms cannot any more be used as evidence for a relativized oracle separation between EQP and BPP, or even P. Both problems are, relative to the oracles, in fact in P."

**Argument, step by step (numbering mine; quoted text is the authors').**

| Step | Statement | Location |
| --- | --- | --- |
| B1 | A "QSL bit" is a pair (b_z, b_x) of classical bits ("computational", "phase"). Gates: X, Z, H swap/invert bits; "A QSL simulation of the quantum Controlled-NOT (CNOT) gate can be constructed from two classical reversible-logic CNOTs. One classical CNOT connects the computational bits in the 'forward' direction, while the other connects the phase bits in the 'reverse' direction, directly implementing the phase kick-back." | §"Quantum Simulation Logic", Fig. 3 |
| B2 | "So far, the presented framework is completely equivalent to Spekkens' model." The QSL Toffoli "implements a classical Toffoli over the computational bits, and some other gate in the phase bits" — identity on phase bits. A QSL permutation π "only changes the computational bits, leaving the phase-bits unchanged". | §"Simulation of the Deutsch-Jozsa algorithm" |
| B3 | Deutsch–Jozsa oracle: "The balanced-function oracle leaves the phase bits unchanged except for the one belonging to the most significant QSL bit in the query-register. A constant-function oracle leaves all phase bits unchanged." → "this QSL algorithm can be simulated on a classical deterministic Turing machine, showing that, relative to the oracle, the Deutsch-Jozsa problem is in P." | same section |
| B4 | Simon oracle. With a basis {vᵏ} of the subspace orthogonal to the secret s: f′ⱼ(x) = x·vʲ = f′ⱼ(x⊕s), g′ⱼ(a) = Σₖ aₖ vʲₖ. "the complete oracle U_f is the map (x,p),(z,w) ↦ (x, p⊕g(w)), (z⊕f(x), w)" where "f(x) = π(f′(x)) = f(x⊕s), g(w) = g′(a) ⊕ g′(w⊕a) = g′(w)". | §"Simon's problem", Eqs. (6)–(7) |
| B5 | "Measurement of the computational bits after the final Hadamard will therefore give a random bit vector y = g(w) that is orthogonal to s, uniformly distributed over the possible values. This reproduces the quantum predictions exactly". | same |
| B6 | Deterministic variant: prepare the answer register as H^{⊗ⁿ}∣w⟩ for basis vectors w; "Iterating ∣w⟩ over a basis for the bit-vector space will produce n values of y that span the bit vector space orthogonal to s." → "This QSL algorithm gives deterministic correct outputs … showing that relative to the oracle, Simon's problem actually lies within P." | same, Fig. 6C |
| B7 | Concession: "This seems to contradict the above-mentioned theorem of Simon … However, there is no contradiction, because the QSL oracle is not a map from n classical bits to n classical bits, which the theorem requires, but a map from n QSL systems to n QSL systems. Thus, the theorem does not apply." | same |
| B8 | Defence: "the appropriate comparison between quantum and classical algorithms is that between algorithms that use only the inputs and outputs of the function or oracle, not the structure of the gate array at hand … And in this paradigm, the QSL simulation reproduces the quantum behaviour." "the essential requirement on these black-box oracles is not structural … The essential requirement is presence of phase kick-back." | §"Equal requirements on quantum and QSL oracles" |
| B9 | "While we still believe that quantum computers *are* more powerful than classical computers, the question arises whether oracle separation really can distinguish quantum computation from classical computation." | Conclusions |

**Audit — the precise step where it fails.**

**The failing step is B4: the definition of the QSL oracle.** In the standard oracle of Simon's problem one query with input x returns f(x) and nothing else. The QSL oracle of B4 returns **two** things per query: f(x) on the computational line, and g(w) = g′(w) on the phase line, where g′ is the linear map whose rows are the chosen basis {vᵏ} of s^⊥. The second output is a *linear functional of s's orthogonal complement*. In the deterministic variant (B6), querying with w = e₁, …, eₙ returns the individual basis vectors v^i — the paper says so: "An example is to use the standard basis, for which the outputs can be calculated through eqns. (6)–(7) to be the individual v_i, in order." — i.e., n vectors spanning s^⊥, from which s follows by linear algebra. That is why the "simulation" needs only n queries; it has nothing to do with QSL gates being cheap.

Three consequences follow, each fatal to the paper's conclusion:

1. **The QSL oracle is not determined by the function f.** The computational channel hides the basis through the unknown permutation π (f = π∘f′). The phase channel hands over g′, i.e., the *un-permuted* structure of f′. Two circuits computing the same f with different bases {vᵏ} yield different phase maps g′. A black-box user of f is entitled to nothing of the sort. So "Simon's problem relative to the QSL oracle" is a different problem from Simon's problem; the theorem is right and the authors' own concession (B7) says so.

2. **B8 does not rescue it.** The authors insist the comparison must be black-box. But the QSL oracle's *input–output behaviour* already reveals internal structure: the phase bit of the query register is flipped by g(w) regardless of x. In quantum mechanics phase kick-back can only be read after interference over an exponentially large superposition (this is exactly what Simon's algorithm does and why it is a quantum algorithm). In QSL the same information is read off a single classical bit after one query. For Deutsch–Jozsa the same thing happens at B3: the QSL oracle's phase line differs between the constant and the balanced case (presence/absence of a phase CNOT), and the algorithm reads that bit in one query. The authors concede the point for Deutsch–Jozsa ("It seems simple to check for presence/absence of the CNOT in the gate array … CNOT presence or absence is in fact required for the algorithm to work") and then answer it with the black-box slogan rather than with an argument.

3. **What the "simulation" actually is.** B1 is the propagation rule for Pauli X-type observables through CNOT gates — the Heisenberg-picture bookkeeping of the stabilizer formalism. The QSL oracle in B4 is precisely the Heisenberg-picture action of the oracle *circuit* of Fig. 6B (CNOTs implementing {vᵏ}, then π) on the phase observable. This propagation is cheap because the oracle is handed over as a Clifford-plus-permutation circuit whose wiring is known. It is a white-box simulation of one particular implementation. Simon's lower bound counts calls to f as a black box, which cannot inspect the wiring. The paper's own remark makes the point: "This linear search procedure works in our setting because the QSL permutation gate π does not influence the phase bits. In the quantum-mechanical case, the quantum gate implementing π does change the phase information" — i.e., the QSL oracle was *defined* (B2) so that π would not hide the phase information.

**Does the paper claim P = BQP?** No. B9 says the authors "still believe that quantum computers *are* more powerful". What it claims is that two oracle separations "cannot any more be used as evidence". That claim is false: Simon's theorem (Ω(2^{n/2}) queries for any randomized classical algorithm with standard oracle access) is untouched, and Bernstein–Vazirani's and Simon's oracle separations for the standard oracle stand.

**Could it be repaired?** Only as the true and uninteresting statement: *relative to an oracle that returns a linear functional of s^⊥ per query, Simon's problem is in P.* No version of QSL gives a classical algorithm with standard oracle access; that is ruled out by a theorem.

---

## 5. Line-by-line audit of the unwritten Nov–Dec 2026 claims

### 5.1 The bare assertion ("I have been saying for YEARS that BQP=BPP", comment #102)

There is no argument. It is noted only because it is the only place in the on-record thread where someone asserts BQP = BPP in his own voice, and it offers nothing to evaluate.

### 5.2 Elon Musk, Dec 4, 2026 — "If we're in a simulation, quantum computing won't be better than conventional computing. That is arguably one of the best tests."

Source: officechai, https://officechai.com/ai/if-were-in-a-simulation-quantum-computing-wont-be-better-than-conventional-computing-elon-musk/ [F], quoting x.com/elonmusk/status/2128761109532287270. officechai reconstructs the reasoning: "a simulation can't be more powerful than the computer running it"; a classical host would pay "that exponential cost"; hence "In that kind of universe, quantum computers would never beat classical ones."

Audit.

1. **The conditional does not discriminate.** If the host computer is quantum, a quantum universe "costs it nothing extra" (officechai's own caveat), and the test says nothing. The simulation hypothesis as usually stated (Bostrom) does not fix the host's architecture.
2. **The conditional's other branch is not P = BQP.** If a *classical* host with polynomial resources per simulated step reproduces all observations, then either large quantum computations fail in the simulated world (physics differs; Skepticland) or BQP ⊆ P. The assertion picks one branch without argument, and even the Skepticland branch does not yield a classical simulation — it yields a failure.
3. **The inference direction is vacuous.** "Quantum computing is not better than classical" would be consistent with a simulation, with P = BQP being simply true in a non-simulated universe, with noise destroying quantum advantage, or with engineering lag. None of these would *test* the simulation hypothesis. Conversely a demonstrated quantum advantage would only rule out *cheap classical* simulations.
4. **There is no budget constraint.** Nothing in the hypothesis says the host is short of exponential resources; a classical host with unlimited compute simulates quantum mechanics exactly, slowly.

This is the "the universe is ultimately classical" folk argument in simulation-hypothesis clothing; §8.3 treats it generally.

### 5.3 Martin Shkreli, Dec 4, 2026 — "galactic" P=BQP and a "PRACTICAL BREAK" of P-256

Source: officechai, https://officechai.com/ai/martin-shkreli-claims-openai-has-disclosed-a-pbqp-result-to-us-intelligence-says-p-256-curve-has-a-practical-break/ [F], quoting x.com/MartinShkreli/status/2128943255794630676.

Audit.

1. **No document, one unnamed source.** officechai: "These claims rest on a single source. Shkreli has not named the 'sources' behind the headlines … OpenAI has not commented publicly, and no paper, preprint or official statement supports the idea that anyone has proved P=BQP."
2. **Self-contradiction.** "P-256 CURVE HAS PRACTICAL BREAK" and the same algorithm "presently galactic". officechai: "It is not clear how a 'presently galactic' algorithm would also produce a practical break of one of the world's most widely deployed curves."
3. **Conflicts with the government position it cites.** officechai reports the joint ONCD/NSA/CISA statement that AI advances "do not pose an immediate, widespread threat to the cryptography in use today".
4. **The speaker's incentives are disclosed** (OpenAI shareholder; his product is the news terminal that carried the headlines). I record this as stated by the source, not as my own finding.

There is no lemma to audit. This is an assertion with an internal contradiction.

---

## 6. Dyakonov and Levin: arguments, not proofs

Boaz Barak's taxonomy [F: https://windowsontheory.org/2017/10/30/the-different-forms-of-quantum-computing-skepticism] is the right frame. He distinguishes **Superiorita** (scalable QCs exist and are exponentially faster), **Skepticland** (QCs cannot be built, "though mathematically they do offer an exponential advantage"; "These skeptics still accept the mathematical conjecture underlying superiorita that BQP contains functions that require exponential time to be computed classically"), and **Classicatopia** (BQP ⊆ BPP). Dyakonov, Levin, Goldreich, Kalai and Alicki all sit in Skepticland. No one on the public record with a written argument sits in Classicatopia except, by Barak's mention, Ed Fredkin (no paper found) and "several researchers (such as Peter Sarnak) [who] have suggested that the marquee problem of integer factoring can be solved by polynomial-time Turing machines" (a conjecture, not a proof).

### 6.1 Mikhail (Michel) Dyakonov

**Sources** [F: abstracts; F: Kalai's post for the list]: "Quantum computing: a view from the enemy camp", arXiv:cond-mat/0110326 (2001); "Is fault-tolerant quantum computation really possible?", arXiv:quant-ph/0610117 (2006, published Wiley 2007); "State of the art and prospects for quantum computing", arXiv:1212.3562 (2012); "When will we have a quantum computer?", arXiv:1903.10760 (2019); "The case against quantum computing", IEEE Spectrum, 15 Nov 2018 [S]; *Will We Ever Have a Quantum Computer?*, Springer 2020; "Thirty years of quantum computing", *Fluctuation and Noise Letters* 24, 2440065 (2025) [F: cited by Kalai].

**Attribution correction.** The task brief refers to "Dyakonov's 'quantum computing bubble'". The well-known piece titled *The Quantum Computing Bubble* is Nikita Gourianov's *Financial Times* op-ed (2022), discussed on Shtetl-Optimized, per Kalai's post [F]. I found no Dyakonov item with that title; Dyakonov's own pieces are listed above.

**Exact claims.** "At a given moment, the state of the hypothetical quantum computer with N qubits is characterized by 2^N quantum amplitudes, which are complex continuous variables … Their values cannot be arbitrary, they must be under our control. For moderate N = 1000, the number of quantum amplitudes greatly exceeds the number of particles in the Universe. Thus the answer to the question in title is: When physicists and engineers will learn to keep under control this number of continuous parameters." (1903.10760) "It seems that the mathematics behind the threshold theorem is somewhat detached from the physical reality, and that some ideal elements are always present in the construction. This raises serious doubts about the possibility of large scale quantum computations, even as a matter of principle." (0610117) IEEE Spectrum: "Could we ever learn to control the more than 10^300 continuously variable parameters defining the quantum state of such a system? My answer is simple. No, never." [S: quoted by The Spectator Australia]. Kalai summarises Dyakonov's five-point case: the threshold theorem "heavily relies on a number of assumptions supposed to be fulfilled exactly, as axioms"; "In the physical world nothing can be exact when one deals with continuous quantities."

**Audit.**

1. **It is not a P = BQP claim.** Dyakonov never says a classical computer can do what a quantum computer would; he says the quantum computer will not exist. This is Skepticland by definition.
2. **The "2^N continuous parameters" argument overcounts what has to be controlled.** The 2^N amplitudes are not independently actuated. A polynomial-size circuit is a list of poly(N) gates; the state is whatever the circuit produces. Error correction means that what must be controlled is the *error rate per gate* — a single small number per gate type — not the "significant digits" of each amplitude. (Contrast Palmer's A4: the same dimension-versus-description conflation.)
3. **The "exactness" critique of the threshold theorem misdescribes its hypotheses.** The theorem (Aharonov–Ben-Or 1997; Kitaev 1997; Knill–Laflamme–Zurek 1996) is stated for *approximate* gates with constant error and stochastic local noise; its hypotheses are inequalities, not exact identities. What survives is a legitimate empirical question — whether real noise is sufficiently local and weak — which is a physics question, not a proof about complexity. IEEE Spectrum's editors amended one sentence of the 2018 article after readers "pointed out to the author instances in the literature that had considered these issues" [S].
4. **Nothing to repair as a complexity claim**, because no complexity claim is made.

### 6.2 Leonid Levin, *Polynomial Time and Extravagant Models* (2003)

**Source.** Section 2 of "The Tale of One-Way Functions", *Problems of Information Transmission* 39(1), 2003; web version https://www.cs.bu.edu/fac/lnd/expo/qc.htm [F].

**Exact claims.** "the amplitudes are exponentially small and deviations in remote (hundredth or even much further) decimal places would overwhelm the content completely." "The major problem is the requirement that basic quantum equations hold to multi-hundredth if not millionth decimal positions where the significant digits of the relevant quantum amplitudes reside. We have never seen a physical law valid to over a dozen decimals." "A 2^n-dimensional space has … nearly orthogonal vectors. The minimal size of a machine which can recognize [a given typical vector] is exponential — far larger than our Universe." "no machine can separate a [typical] state from the set of all states more distant from it than QC tolerates. So, what thought experiments can probe the QC to be in the state described with the accuracy needed?" "QC of the sort that factors long numbers seems firmly rooted in science fiction." And: "It is worth noting that the reasons why QC must fail are by no means clear; they merit thorough investigation." Final sentence: "The rest of the article ignores any extravagant models and stands fully committed to the Polynomial Overhead Church–Turing Thesis: Any computation that takes t steps on an s-bit device can be simulated by a Turing Machine in s^{O(1)}t steps within s^{O(1)} cells."

**Audit.**

1. **Levin states his position as a thesis, and Barak classifies it as Skepticland.** Levin accepts that BQP contains functions that are hard classically; he argues that the model is not physically realizable. Per Gil Kalai's post, Levin wrote to him in 2015: "My skepticism is not based on specific obstacles. When I read Harry Potter or Tolkien, I do not bother with finding specific obstacles" [F]. Per a comment of Aaronson's that Kalai quotes (April 29, 2026), Levin "reaffirmed that, for him, quantum computing remains 100% a hoax and garbage" [F].
2. **The "remote decimals" argument fails because the model is discrete, not analog.** Bernstein–Vazirani (1993) and the fault-tolerance theorems show that a quantum computation can be carried out with a *finite* gate set approximated to constant precision, with poly(log 1/ε) overhead per gate (Solovay–Kitaev), and that amplitudes need only O(poly) bits [F: KetQat snippet "BQP ⊆ P^#P from Bernstein and Vazirani"; F: cslib manual "acceptance as a GapP function divided by 2^h"]. No individual amplitude of size 2^{−500} is ever controlled; the answer's probability is amplified to ≥ 2/3 by interference and repetition, and the output (a factorisation) is checked by multiplication. Levin's own bracketed remark concedes the relevant distinction when he notes that "some states are nicer, with ways to distinguish them from all distant states. But are there arguments for all Quantum Factoring states to be so nice?" — the answer is yes: every state in a poly-size circuit is "nice" in exactly this sense (short description).
3. **The "too small universe" cardinality argument proves the wrong thing.** It shows that *generic* states cannot be tomographically verified. Quantum computation does not require tomography of generic states; it requires correct output statistics, which are verified on the output. Atia–Aharonov, arXiv:1610.09619, "Fast-forwarding of Hamiltonians and Exponentially Precise Measurements", is cited by Kalai as presenting "a very strong violation of the energy-time uncertainty relation … based on Shor's factorization algorithm" [F: Kalai's description; paper not read].
4. **Levin says so himself.** "The reasons why QC must fail are by no means clear." There is no proof here to audit.

### 6.3 Other Skepticland items (not audited line by line; listed for completeness)

| Author | Claim | Why it is not a P = BQP proof |
| --- | --- | --- |
| Robert Alicki | thermodynamic / KMS no-go arguments against quantum memory and fault tolerance (quant-ph/0006018, 0006080, 0411008, 0603260, 0901.0811, 1310.8457) [F: Kalai's list] | Physics of noise; no classical simulation offered |
| Gil Kalai | "noise-sensitive" distributions cannot support robust quantum information at scale (arXiv:2008.05188; Notices AMS 2016) [F: Kalai's post] | Kalai writes "Skeptics of Quantum Computers: BPP is the computational class representing computation in the physical world" — a conjecture about noisy devices, not a theorem about BQP [S: roadmap post snippet] |
| Oded Goldreich | QC is a "weird model" unworthy of study; "QM says that certain things are not impossible, but it does not say that every thing that is not impossible is indeed possible" [F: Kalai's post quoting] | Methodological essay |
| Vischi, Ferialdi, Trombettoni, Bassi | CSL noise "could spoil the quantum computation of practical algorithms on large devices" (arXiv:2201.05114) [F: abstract] | Conditional on CSL being true |
| Tim Palmer | RaQM | §4.1 |
| Karl Svozil, Nikita Gourianov, Moshe Vardi, Liam McGuinness | "long-term goals might not be achievable even in principle"; "The Quantum Computing Bubble"; "Count me a quantum skeptic!"; metrology argument [F: Kalai's post] | Op-eds; Skepticland |

### 6.4 viXra listings (2025–2026)

I read the viXra Quantum Physics and Data Structures listings [S] and Ohta's author page [F]. None of these items claims P = BQP or offers a classical simulation. I did not read the PDFs; the one-line comments below are based on the listing abstracts only.

| Item | Listing abstract (verbatim excerpt) | Comment on the abstract |
| --- | --- | --- |
| Bagaturia, Melikishvili, Khelashvili, Turashvili, "Quantum Discreteness" viXra:2603.0100; "Quantum Superposition" viXra:2603.0098; "Quantum Entanglement" (Mar 18, 2026) | "we will show that the practical implementation of this idea will be impossible, since the arguments that are indicated as the basis of this implementation contradict the principles of quantum mechanics" | Asserts a contradiction with QM; no complexity content |
| Sergei Esipenko, 17 pp., viXra:2603.0063 (Mar 12, 2026) | "We conclude that the precision requirements for useful quantum computation are, by all available experimental evidence, physically unachievable" — argued by analogy with billiard-ball and soldier-crab computing. viXra admin note: "Please submit article written with AI assistance to ai.viXra.org" | Analogy, not proof; Dyakonov-type precision argument |
| Masataka Ohta, "Computational Complexity of Quantum Error Correction", viXra:2502.0044 (replaced Mar 13, 2025) [F: author page; abstract from listing] | "QEC … for N quantum parallel computations must correct N different errors, which requires O(N) correction information, which makes hardware complexity of QEC circuit O(N), which is no better than classical N parallel computations … which means quantum supremacy with QEC is denied" | Misreads QEC: an [[n,k,d]] code protects k logical qubits whatever the error is, using n−k syndrome bits read in parallel each round; "O(N) information" is a polynomial overhead, exactly what the threshold theorem permits. Also "quantum parallelism" is the pop-science picture Aaronson's blog tagline refutes |

Ohta also has "Quantum Error Correction Inapplicable to Really Superpositioned States" (viXra:2105.0075, 2021) and "Limitation on Effective Degree of Quantum Parallelism" (viXra:1711.0141, 2017/18) [F: author page].

---

## 7. The real November 2026 results and what they do not show

### 7.1 Turturean, "A proof of the Aaronson-Ambainis conjecture" (arXiv:2611.09773, 6 Nov 2026); exposition by Blanc, Docter, Strassle, Tan (arXiv:2611.11626, 8 Nov 2026)

**Statement.** "every function f: {−1,1}ⁿ → [−1,1] of degree at most d ≥ 1 has a variable of influence at least c·Var(f)^{5/2}/d⁶ … Thus, as Aaronson and Ambainis anticipated, superpolynomial quantum speedups in the query model require structure, such as a promise on the inputs." [F] The exposition: "This implies that quantum query algorithms for decision problems can be efficiently simulated classically on most inputs." [F]

**Why this is not BQP ⊆ BPP (four separate reasons).**

1. **Query model, not circuit model.** The simulation conjecture, as stated in the exposition [F], is: "For every ε,δ > 0 there is a classical algorithm that makes poly(t, 1/ε, 1/δ) queries to x and approximates the acceptance probability of A to within an additive ε on a 1−δ fraction of inputs." It counts *queries to an oracle*; the non-oracle part of the circuit is not the source of any quantum speedup. Shor's algorithm's speedup comes from evaluating a *computable* function (aˣ mod N) on a superposition — i.e., from circuit structure that the conjecture explicitly sets aside.
2. **Average case, not worst case.** "on most inputs" means a 1−δ fraction under the uniform distribution on oracles. Simon's and Shor's promises hold on an exponentially small fraction of oracles. The exposition itself notes: "such speedups … rely on a stringent promise on the input — one that is only satisfied by a tiny fraction of all inputs." The simulator carries no guarantee on the promised inputs, which are the only ones that matter for the decision problem.
3. **Decision problems only.** "The simulation conjecture concerns decision problems, and its natural analogue for search problems is false." (Yamakawa–Zhandry's random-oracle quantum speedup for NP search is unaffected.) [F]
4. **It leaves the complexity question where it was.** Exposition, Claim 1.1: "Assume the AA conjecture. If BQP ⊄ HeurP relative to a random oracle then PromiseBPP ≠ PromiseBQP." The authors read this as "an approximate equivalence between the status of the BPP vs. BQP problem in the random oracle and unrelativized worlds", and they write of the random-oracle BPP-vs-BQP question: "This question remains open." [F] The conjecture was the *explanation* of why known speedups need structure; proving it was expected and bounds nothing.

The Lean formalization is at github.com/physical-superintelligence/aaronson-ambainis per the abstract page [F]. I did not check it.

### 7.2 Meichanetzidis, Laakkonen, Yeung, Benedetti, Buhrman, "Implications of Sub-Exponential Counting for Quantum Advantage" (arXiv:2611.41566, 30 Nov 2026; Quantinuum and MIT)

**Statement.** Taking as given OpenAI's and Anthropic's claimed #3-SAT algorithms running in exp[O(v/√log v)], the authors show: amplitude evaluation for n qubits and G gates in time 2^d · T_#3SAT(O(n+G)) + O(2^d); sub-exponential in n "if G = o(n√(log n))". "This bound on G clearly does not contain all polynomial-sized circuits, but is satisfied by any circuit of depth o(√log n)." For Shor: "G = Θ(n² log n) using the O(n log n) multiplication algorithm … More practical implementations scale as G = Θ(n³)"; Regev's algorithm G = Θ(n^{3/2}). Even a *quasi-polynomial* #k-SAT algorithm "would show that any quantum advantage can be at most quasi-polynomial (i.e. BQP ⊆ QP)". [F]

**Why this is not BQP ⊆ P.** The paper is an argument *against* the view that the new counting algorithms change the quantum-advantage picture. Two further points from it are useful for this audit: (i) a relative-error estimate per term "does not guarantee an additive-error estimate of the sum, as large cancellations between terms may occur. Indeed, if this were possible, it would imply that BQP ⊆ BPP^NP" [F] — this is the path-sum sign problem in complexity language; (ii) Dias–Lima (arXiv:2611.00517) estimate the new 3-SAT algorithms beat brute force "only when n > 2^{5.5·10^{11}}" [F: as cited].

### 7.3 cslib-frontier: PostBQP = PP in Lean (reported merge Nov 27)

Reported by AppleScoop [F]; commit not verified. It re-proves Aaronson's 2004 theorem. It implies nothing about P vs BQP: BQP ⊆ PP has been known since 1997, and P vs PP is open.

### 7.4 Anthropic's lattice papers (30 Nov 2026)

A *quantum* algorithm result: "Galactic quasi-polynomial quantum algorithms for integral and module lattices", with Lean formalization, per postcutoff [F] and *Nature* [F]. CIRG: "Anthropic said it found no improvement in classical (non-quantum) attacks" [F]. Its relevance here is only that it is what the "MIT workshop" rumor was about.

### 7.5 Google's factoring manuscripts (25 Nov 2026)

Per Sulat [F] and Aaronson's comment #27 [F]: unconditional L_N[1/3, 105] and deterministic sub-exponential bounds — asymptotic theory with no practical effect; factoring is not shown to be in P.

---

## 8. Folk arguments for classical simulability, and exactly where each fails

### 8.1 "The path integral is just a sum"

**The argument.** The amplitude of a circuit C = U_T···U_1 is ⟨y|C|x⟩ = Σ_{z₁,…,z_{T−1}} Π_t ⟨z_t|U_t|z_{t−1}⟩. Each factor is one of finitely many small complex numbers. A classical computer can add. So a classical computer can compute the amplitude.

**Where it fails.**

1. **The number of terms is exponential.** Each 2-qubit gate layer leaves n − 2 qubits free to take any intermediate value; the sum runs over up to 4^{(n−2)T} index tuples for an n-qubit, T-gate circuit. Adding 2^{Ω(n)} numbers is not polynomial time. Bernstein–Vazirani's result is exactly this sum rewritten as a GapP function divided by 2^h (h = number of Hadamards) [F: cslib manual snippet]; the #P oracle is doing the exponential work.
2. **The terms do not have a common sign, so one cannot sample.** For a classical probabilistic computation the analogous sum is a sum of non-negative probabilities, and Monte Carlo estimation with bounded relative error is possible. For amplitudes the terms are complex and cancel; the result can be smaller than the typical term by an exponential factor. An unbiased estimator built by sampling paths has variance governed by Σ|aₖ| (the "one-norm"), which is exponential for the circuits that matter. This is the sign problem; in complexity language: "a relative-error estimate of each term in the sum does not guarantee an additive-error estimate of the sum, as large cancellations between terms may occur" [F: arXiv:2611.41566]. The classes of circuits that *are* efficiently simulable (stabilizer, non-negative Wigner function, low treewidth, matchgate, small stabilizer rank) are exactly the ones where a sign-free or low-rank representation exists.
3. **Exact evaluation is provably hard.** "Approximating an amplitude of a polynomial-sized quantum circuit to inverse-polynomial additive error is BQP-hard" [F: arXiv:2611.41566]. Efficient exact sampling from even the restricted IQP (commuting) circuits "would collapse [the polynomial hierarchy] to its third level" [S: Bremner–Jozsa–Shepherd, arXiv:1005.1407 abstract]. Any "sum" argument that ignores cancellation proves too much: it would also put #P-complete problems in P.
4. **Tensor-network contraction hides the same exponential.** Contracting the circuit's tensor network costs 2^{O(tw)} in the treewidth tw of the interaction graph (Markov–Shi 2008), and "can be 2^{Θ(n)} even for circuits of depth four" [F: arXiv:2611.41566 citing Markov–Shi, Thm 1.7]. The #SAT-based approach of §7.2 costs exp[O((n+G)/√log(n+G))] — sub-exponential, not polynomial, and only for G = o(n√log n).

### 8.2 "Amplitudes are complex numbers a classical computer can track"

**The argument.** There is nothing uncomputable about amplitudes; a classical computer stores complex numbers; therefore it can simulate.

**Where it fails — and where it does not.**

- **Precision is *not* the obstruction.** Amplitudes arising from a finite gate set can be approximated to inverse-polynomial additive error using poly bits; this is what makes BQP ⊆ PP a theorem and what makes "remote decimals" arguments (Levin §6.2, Dyakonov §6.1, Esipenko §6.4) miss. Dawson et al. (quant-ph/0408129) show the amplitudes can be encoded as solutions of polynomial equations over 𝔽₂ [F: as cited in arXiv:2611.41566]. A correct proof of P = BQP would be allowed to use this; a wrong one often *relies* on it being false.
- **Count is the obstruction.** There are 2ⁿ amplitudes. Writing them down is 2^{Ω(n)} work, and after a few layers of generic gates all of them are nonzero. "Track only the ones that matter" has no polynomial-size specification in general: which amplitudes matter is the output of the computation.
- **"Sparse tracking" is not a complexity measure.** The number of nonzero amplitudes of H^{⊗ⁿ}∣0⟩ is 2ⁿ and yet it is trivial. The right measures (treewidth, rank-width, stabilizer rank, magic) are each exponential for some polynomial-size circuit family, and no single known measure is polynomial for all of them.

### 8.3 "The universe is ultimately classical, so quantum computers must be simulable"

**The argument.** Underlying reality is classical/digital (cellular automaton, Bohmian particles, a simulation); quantum mechanics is a bookkeeping device; therefore a classical computer can reproduce anything a quantum computer does.

**Where it fails.**

1. **A classical ontology is not a classical *efficient* simulation.** Bohmian mechanics reproduces QM by evolving particle positions along the guidance equation, which requires the wavefunction on the full 2ⁿ-dimensional space. 't Hooft's Cellular Automaton Interpretation (arXiv:1405.1548) presents "models that are classical in essence, but can be analysed by the use of quantum techniques" and reconciles them with Bell's theorem through superdeterminism [F: abstract]; the abstract makes no claim that the quantum predictions can be *computed* efficiently from the ontological state. (I did not audit the book.)
2. **Discreteness is not classicality.** Ordinary quantum computation already uses a discrete finite gate set (Clifford+T, or Toffoli+H) with poly-bit precision (§8.2). A digital underlying world is fully compatible with BQP ≠ BPP. Palmer's RaQM (§4.1) therefore cannot infer "no advantage" from "discrete Hilbert space"; it has to *postulate* that the relevant states are undefined.
3. **The dichotomy is real but it is not an argument.** If nature literally were a classical cellular automaton whose local updates reproduce all observations in polynomial time per step, then either large quantum computations would fail in that world (physics departs from QM: Skepticland) or BQP ⊆ P. The hypothesis does not tell you which, and neither branch supplies a classical algorithm. Choosing the second branch is the whole of P = BQP, assumed rather than proved.
4. **The Bell constraint.** Any locally causal underlying theory must be superdeterministic ('t Hooft, Palmer) or violate measurement independence in some other way; that is a physics debate with its own literature, and it has no bearing on the complexity-theoretic question.
5. **The simulation variant (Musk, §5.2)** additionally depends on the host's architecture and budget, which the hypothesis does not fix.

---

## 9. What a genuine proof of P = BQP would require

**The object to be produced.** A deterministic (or bounded-error randomized) classical algorithm A and a polynomial p such that, for every uniform family {C_n} of circuits over a fixed finite universal gate set (e.g., Clifford+T or Toffoli+H), every n, and every input x, A(C_n, x) runs in time p(n) and decides whether Pr[C_n accepts x] ≥ 2/3 or ≤ 1/3 — equivalently, approximates the acceptance probability to additive 1/6 (amplification gives 1/poly). The algorithm must handle fault-tolerant circuits with poly(n) T-count, not just a restricted fragment.

**Constraints any such proof must satisfy.**

1. **It must be non-relativizing.** Bernstein–Vazirani gave an oracle A with BQP^A ⊄ BPP^A; Simon's oracle gives an exponential query gap; Raz–Tal give an oracle with BQP^A ⊄ PH^A; Fortnow–Rogers give one with P^A = BQP^A. A technique that treats part of the circuit as a black box (which is what every query-model argument does, §7.1) cannot work: it would prove the relativized statement too, which is false. The proof must use the fact that real oracles (e.g., modular exponentiation) are *computed* by circuits with structure.
2. **It must put the exponential somewhere and then remove it.** The path sum (§8.1) has 2^{Ω(n)} terms; a proof must exhibit a polynomial-size representation of the cancellation pattern for *all* polynomial-size circuits, which the Markov–Shi treewidth bound shows is impossible for general tensor networks unless the representation is of a new kind.
3. **It must not rely on amplitude precision being small.** Poly-bit amplitudes are a theorem, not a conjecture (§8.2); conversely, it must not assume only poly-many amplitudes are needed.
4. **It must be consistent with the known containments and separations.** P = BQP implies BQP ⊆ P ⊆ PH, which contradicts no unrelativized result. It would not by itself collapse PH, settle P vs NP, or touch post-quantum cryptography beyond putting factoring and discrete log in P. Notably, no "unlikely consequence" is known for P = BQP on decision problems: Aaronson–Arkhipov list as an open question "what about decision problems? Can we derive some unlikely collapse of classical complexity classes from the assumption that P = BQP or PromiseP = PromiseBQP?" [S: ToC paper snippet]. So P = BQP is not known to be false by any standard complexity argument; it is disbelieved because of the oracle evidence and the failure of 30 years of classical factoring research.
5. **It must yield a concrete classical factoring algorithm.** Shor (1994) and Proos–Zalka (2003) put factoring and elliptic-curve discrete log in BQP [F: vibemathlab]. A P = BQP proof whose corollary does not factor, or whose polynomial is n^{10,000} (Miers's "more memory than exists on Earth" point [F]), would still be a theorem — but a claim that cannot be run on toy instances is not a proof, it is a sketch.
6. **It should be machine-checked.** The Nov 2026 episodes set the standard: Lean certificates (VP ≠ VNP, RH, the Anthropic lattice papers, Turturean's AA proof). "Exact statement, polynomial degree, explicit algorithm, who checked it" — vibemathlab's checklist [F].

**How to test the next claim quickly.**

| Question | If the answer is "no" or "none" |
| --- | --- |
| Is there a document with a named author? | Stop; it is a rumor |
| Is the exact statement P = BQP, BPP = BQP, PromiseBQP ⊆ PromiseBPP, SampBQP ⊆ FBPP, or BQP ⊆ HeurBPP? | These are different claims with different evidence |
| Does the argument work relative to *any* oracle? | Then it is wrong (constraint 1) |
| Does it change the oracle, the gate set, or the input distribution mid-stream? | Then it proves something else (§4.2, §7.1) |
| Where did the exponential go? Count the paths / contraction width / #SAT variables | If it is still there, the "simulation" is exponential (§7.2) |
| Does it need amplitudes with more than poly bits, or fewer than 2ⁿ amplitudes, without proof? | Both are the standard failure modes (§8.2) |
| Does it modify quantum mechanics? | Then it is a physics proposal, not a complexity proof (§4.1, §6) |
| Run it: does it give a classical factoring algorithm? On what size does it beat trial division? | No run, no claim |

---

## 10. Sources

**Primary, fetched [F]**

- Scott Aaronson, "HOLY SHIT HOLY SHIT HOLY SHIT HOLY SHIT", Shtetl-Optimized, 25 Nov 2026 (updates 26 Nov): https://scottaaronson.blog/?p=10379 — post and comments #1–~240 read (grep for BQP/BPP/recalibrate).
- Scott Aaronson, "PHYS771 Lecture 14: Skepticism of Quantum Computing": https://www.scottaaronson.com/democritus/lec14.html [S]
- Leonid Levin, "Polynomial Time and Extravagant Models" (§2 of *The Tale of One-Way Functions*, 2003): https://www.cs.bu.edu/fac/lnd/expo/qc.htm
- Boaz Barak, "The different forms of quantum computing skepticism", 30 Oct 2017: https://windowsontheory.org/2017/10/30/the-different-forms-of-quantum-computing-skepticism
- Gil Kalai, "Robert Alicki, Michel Dyakonov, Leonid Levin, Oded Goldreich, and Others – A Summary of Some Skeptical Views On Quantum Computing", 17 Feb 2025: https://gilkalai.wordpress.com/2025/02/17/robert-alicki-michel-dyakonov-leonid-levin-oded-goldreich-and-others-a-summary-of-some-skeptical-views-on-quantum-computing
- Tim Palmer, "Rational Quantum Mechanics: Testing Quantum Theory with Quantum Computers", arXiv:2510.02877 (v1 19 Sep 2025; v3 15 Feb 2026): https://arxiv.org/abs/2510.02877 ; https://arxiv.org/html/2510.02877v3
- Niklas Johansson, Jan-Åke Larsson, "Efficient classical simulation of the Deutsch-Jozsa and Simon's algorithms", arXiv:1508.05027 (v4 5 Mar 2018; *Quantum Inf. Process.* 16:233, 2017): https://arxiv.org/abs/1508.05027 ; https://arxiv.org/html/1508.05027v4
- M. I. Dyakonov, "When will we have a quantum computer?", arXiv:1903.10760 (26 Mar 2019): https://arxiv.org/abs/1903.10760
- M. I. Dyakonov, "Is Fault-Tolerant Quantum Computation Really Possible?", arXiv:quant-ph/0610117 (14 Oct 2006): https://arxiv.org/abs/quant-ph/0610117
- Gerard 't Hooft, "The Cellular Automaton Interpretation of Quantum Mechanics", arXiv:1405.1548 (v3 21 Dec 2015): https://arxiv.org/abs/1405.1548
- Vischi, Ferialdi, Trombettoni, Bassi, "Fundamental limits of superconducting quantum computers", arXiv:2201.05114 (2022): https://arxiv.org/abs/2201.05114
- David Turturean, "A proof of the Aaronson-Ambainis conjecture", arXiv:2611.09773 (6 Nov 2026): https://arxiv.org/abs/2611.09773
- Guy Blanc, Jordan Docter, Carmen Strassle, Li-Yang Tan, "Proof of the Aaronson-Ambainis Conjecture: An Exposition", arXiv:2611.11626 (8 Nov 2026): https://arxiv.org/abs/2611.11626 ; https://arxiv.org/html/2611.11626v1
- Konstantinos Meichanetzidis, Tuomas Laakkonen, Richie Yeung, Marcello Benedetti, Harry Buhrman, "Implications of Sub-Exponential Counting for Quantum Advantage", arXiv:2611.41566 (30 Nov 2026; Quantinuum, MIT): https://arxiv.org/abs/2611.41566 ; https://arxiv.org/html/2611.41566v1
- Tyler Orden (vibemathlab), "Has anyone proved P = BQP? What it would mean", 27 Nov 2026, updated 29 Nov 2026: https://www.vibemathlab.com/guide/has-anyone-proved-p-equals-bqp
- Carlos Ruiz (AppleScoop), "P = BQP rumor: what it would mean for quantum computers", 29 Nov 2026: https://applescoop.org/story/p-equals-bqp-rumor-mit-workshop-quantum-computers-explained
- Post-Cutoff, "Aaronson: 'beginning of an AI singularity'", filed 26 Nov 2026, verified 30 Nov 2026: https://postcutoff.com/e/2026-11-25-aaronson-ai-singularity-post-lab-crypto-bombshells/
- Post-Cutoff, "Cryptographers form CIRG; MIT 'Anthropic results' panel", filed 30 Nov 2026, verified 1 Dec 2026: https://postcutoff.com/e/2026-11-29-cryptography-incident-review-group-mit-lattice-workshop-anthropic/
- Post-Cutoff, "Anthropic's lattice papers: quantum quasi-polynomial Module-LWE", filed 1 Dec 2026, verified 2 Dec 2026: https://postcutoff.com/e/2026-11-30-anthropic-lattice-papers-quantum-module-lwe-algorithm/
- Davide Castelvecchi, "Has AI just cracked Internet encryption? Rumoured 'bombshell' stuns scientists", *Nature* news, 26 Nov 2026, updated 1 Dec 2026: https://www.nature.com/articles/d41586-026-03875-6
- JP Caparas (Sulat), "Cryptographers form a review group as AI factoring rumours spread", 27 Nov 2026: https://news.sulat.com/2026/11/27/ai-factoring-rumour/
- OfficeChai, "If We're In A Simulation, Quantum Computing Won't Be Better Than Conventional Computing: Elon Musk", 4 Dec 2026: https://officechai.com/ai/if-were-in-a-simulation-quantum-computing-wont-be-better-than-conventional-computing-elon-musk/
- OfficeChai, "Martin Shkreli Claims OpenAI Has Disclosed A P=BQP Result To US Intelligence, Says P-256 Curve Has A 'Practical Break'", dated 5 Dec 2026 (post of 4 Dec): https://officechai.com/ai/martin-shkreli-claims-openai-has-disclosed-a-pbqp-result-to-us-intelligence-says-p-256-curve-has-a-practical-break/
- viXra Quantum Physics listing: https://vixra.org/quant ; viXra author page, Masataka Ohta: https://vixra.org/author/masataka_ohta ; viXra:2502.0043 (resolved to Saxena, "Duality Between Lines and Points"): https://vixra.org/abs/2502.0043

**Via mirrors or secondary sources only [M]**

- Tarun Kathuria (X, 26–27 Nov 2026): https://www.teapawt.org/_TarunKathuria/status/2126060813140336702 ; https://nitter.gq/_TarunKathuria/status/2126060813140336702
- Ian Miers (X, 26 Nov 2026): https://www.teapawt.org/secparam/status/2126079107817787693
- Elliot Glazer (X, 26 Nov 2026): https://www.teapawt.org/ElliotGlazer/status/2126075623592358337
- Aaronson comment #23 under https://scottaaronson.blog/?p=10362 (24 Nov 2026), as quoted by Sulat.

**Search-result snippets only [S]**

- Henry Yuen thread (X, 27 Nov 2026, 3:43 PM): https://x.com/henryquantum/status/2126341198952505776
- Andrew Curran (X, 25 Nov 2026): https://x.com/AndrewCurran_/status/2125589468786909510 (also quoted by Sulat [F])
- AGI Hunt, "P=BQP 'proof' rumor from closed-door MIT workshop debunked", 4 Dec 2026: https://agihunt.info/en/p/1a21be000e3582cbbf98ce7c4b4
- uslab.ai, "Could P equal NP? What if P equals BQP too?", 2 Dec 2026: https://www.uslab.ai/en/blog/p-vs-np-p-vs-bqp
- KetQat, "Separating BQP from classical complexity classes without oracles (open problem)", updated 1 Dec 2026: https://ketqat.com/commons/frontier/bqp-versus-classical-separation-without-oracles
- cslib-community/cslib-frontier manual: https://github.com/cslib-community/cslib-frontier/blob/main/manual/circuits-logic-and-other-models/algebraic-and-quantum.md
- M. Dyakonov, "The Case Against Quantum Computing", IEEE Spectrum, 15 Nov 2018: https://spectrum.ieee.org/the-case-against-quantum-computing ; quoted in The Spectator Australia, "Quantum delusions", 8 May 2024: https://www.spectator.com.au/2024/05/quantum-delusions/
- Bremner, Jozsa, Shepherd, "Classical simulation of commuting quantum computations implies collapse of the polynomial hierarchy", arXiv:1005.1407: https://arxiv.org/html/1005.1407v1
- Aaronson, Arkhipov, "The Computational Complexity of Linear Optics", ToC 9(4) 2013 (open question on decision problems): https://theoryofcomputing.org/articles/v009a004/v009a004.pdf
- Lipton, Regan, Rudra, "Simulating Special but Natural Quantum Circuits", arXiv:1201.3306: https://arxiv.org/pdf/1201.3306
- Aharonov, Landau, Makowsky, "The quantum FFT can be classically simulated", quant-ph/0611156 (OpenAlex): https://openalex.org/works/W1620946649
- Browne, "Classical simulability and the significance of modular exponentiation in Shor's algorithm", PRA 76, 060302(R) (2007): http://link.aps.org/doi/10.1103/PhysRevA.76.060302
- Geerts et al., arXiv:2610.00547: https://arxiv.org/abs/2610.00547 ; Nelson et al., arXiv:2610.00548: https://arxiv.org/html/2610.00548v2
- Gil Kalai, "Roadmap for the Debate about Quantum Computers", 11 Feb 2025: https://gilkalai.wordpress.com/2025/02/11/roadmap-for-the-debate-about-quantum-computers
- MathOverflow, "What impact would P=BQP have on NP?" (2014; Fortnow–Rogers oracle with P = BQP): https://mathoverflow.net/questions/178177/what-impact-would-p-bqp-have-on-np

**Not verified**

- The Nov 27 cslib-frontier merge commit for PostBQP = PP (reported by AppleScoop).
- The Japanese-language post that started the "proven at MIT" wording (reported by Kathuria via mirror).
- The "Haider" X post saying "PROVEN" (reported by AppleScoop).
- Palmer's Supporting Information and companion paper; Johansson–Larsson ref. [20]; the viXra PDFs; the OpenAI/Anthropic #SAT and lattice manuscripts and their Lean developments; Turturean's Lean formalization.

---

## 11. Corrections to the task brief

| Brief said | Finding |
| --- | --- |
| "Dyakonov's 'quantum computing bubble'" | The "bubble" op-ed is Nikita Gourianov's (*Financial Times*, 2022), per Kalai. Dyakonov's pieces are listed in §6.1. |
| "arXiv:2611.41566 (Quantinuum/MIT)" | Confirmed: affiliations "Quantinuum, Massachusetts Institute of Technology" in the HTML [F]. |
| "Turturean … gives only heuristic/average-case classical simulation of quantum QUERY algorithms for decision problems" | Confirmed and sharpened in §7.1: poly(t)-query classical simulation of the acceptance probability "on a 1−δ fraction of inputs", decision problems only. |
| "a PSPACE-complete oracle makes P = BQP" | Consistent with the trackers' logic (P = PSPACE relative to such an oracle); I did not fetch a primary source for this specific oracle statement in this audit. |
