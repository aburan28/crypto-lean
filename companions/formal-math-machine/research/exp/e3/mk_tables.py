#!/usr/bin/env python3
"""Build the markdown tables of REPORT.md directly from results/*.json (no hand transcription).
Usage: python3 mk_tables.py > results/tables.md"""
import json, os, math
import numpy as np
RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")


def J(n):
    return json.load(open(os.path.join(RES, n + ".json")))


def pct(x):
    return "n/a" if x is None else ("%.3g" % x)


def r3(x):
    return "n/a" if x is None else ("%.3f" % x)


out = []
# ---------------- Forrelation grid (n = 3) ----------------
F = J("forrelation")
out.append("### Table A — Forrelation, n = 3 (N = 16 input bits, T = 2): the 70 canonical trees\n")
out.append("| ε | δ | v₀/Var(p) | rule | root stop? | max depth | leaves | |B_ε| | density(B) ≤ δ ? | B = {‖Φ‖>2ε} ? | K_thm |")
out.append("|---|---|---|---|---|---|---|---|---|---|---|")
var3 = F["n3"]["var"]
for x in F["n3"]["instances"]:
    if x["eps"] < 0.2:
        continue
    out.append(f"| {x['eps']} | {x['delta']} | {x['v0']/var3:.2f} | {x['rule']} | {'yes' if x['frac_root_stop'] else 'no'} | {x['max_depth']} | {x['n_leaves']} | {x['n_bad']} | "
               f"{'yes' if x['density'] <= x['delta'] else 'NO'} | {'yes' if x['bad_equals_inputs_absPhi_gt_2eps'] else ('trivially (empty)' if x['n_inputs_absPhi_gt_2eps'] == 0 else 'no')} | {x['budget_K_theorem']:.1e} |")
dens_ok = all(x["density"] <= x["delta"] for n in ("n1", "n2", "n3") for x in F[n]["instances"])
ntrees = sum(len(F[n]["instances"]) for n in ("n1", "n2", "n3"))
out.append(f"\nAll {ntrees} trees at n = 1, 2, 3 satisfy density(B_ε) ≤ δ: **{dens_ok}**. "
           f"Smallest ratio (proven influence threshold w₀)/(actual max influence) over all internal nodes of the n = 3 grid: "
           f"{min(x['min_infmax_over_w0'] for x in F['n3']['instances'] if x['min_infmax_over_w0'] is not None):.2e} "
           f"(the theorem's constant is astronomically loose, as expected).\n")
out.append("Root-stop and Var summary by n:\n")
out.append("| n | N | Var(p) | std(Φ)·2^{n/2} | P(|Φ| ≥ 1/2) | P(|Φ| ≥ 0.7) | p ∈ (1/3, 2/3) | v₀/Var ≥ 1 ⟹ |")
out.append("|---|---|---|---|---|---|---|---|")
Mx = J("misc_exact")["forrelation_total_function_check"]
for n in ("n1", "n2", "n3"):
    r = F[n]
    out.append(f"| {n[1]} | {r['N']} | {r['var']:.5g} | {r['phi_std_scaled']:.4f} | {r['P_absPhi_ge']['0.5']:.4g} | {r['P_absPhi_ge']['0.7']:.4g} | "
               f"{Mx[n]['frac_p_in_forbidden_zone_1_3_to_2_3']:.4g} | B = {{|Φ| > 2ε}} exactly (verified) |")
# ---------------- structure analyses for Forrelation n=3 ----------------
out.append("\n### Table B — Forrelation n = 3, transition-window bad sets: invariance and cheap statistics\n")
out.append("| (ε, δ, rule) | |B| | density | leaves (with bad) | size-weighted E[queries] of 16 | XOR-translation stabiliser | permutation stabiliser | low-degree Fourier mass / random baseline (deg 1,2,3,4) | q-query cover: min flag rate with zero FN, q = 1, 2, 3 (random-set median) |")
out.append("|---|---|---|---|---|---|---|---|---|")
for x in F["n3"]["analyses"]:
    a = x["analysis"]
    if x["n_bad"] == 0:
        continue
    N = 16
    h = a["leaf_depth_hist"]
    sizes = [c * 2.0 ** (N - d) for d, c in enumerate(h)]
    eq = sum(d * s for d, s in zip(range(len(h)), sizes)) / 2 ** N
    sig = a["signature_class_sizes"]
    perm = "trivial (16 distinct Fourier signatures)" if len(sig) == 16 else f"classes {sig}"
    cov = "; ".join(f"{c['best_flag_rate']:.3g} ({c['random_baseline_median']:.3g})" for c in a["predictors"]["covers"])
    ld = ", ".join(f"{d['ratio']:.2f}" for d in a["low_degree_fourier"])
    out.append(f"| ({x['tree']['eps']}, {x['tree']['delta']}, {x['rule']}) | {x['n_bad']} | {x['density']:.4g} | {x['tree']['n_leaves']} ({a['n_leaves_with_bad']}) | {eq:.2f} | "
               f"{a['xor_translation_stabilizer_size']} (elements {[hex(e) for e in a['xor_stabilizer_elements']]}) | {perm} | {ld} | {cov} |")
out.append("\nRandom-set baseline for the XOR stabiliser (200 random subsets of equal size in each analysis): sizes observed = "
           + str(sorted({s for x in F["n3"]["analyses"] if x["n_bad"] > 0 for s in x["analysis"]["random_set_xor_stabilizer_sizes"]})) + ".\n")
# ---------------- predictor FN rates (generic over all analyses with non-empty B) ----------------
def pred_rows(doc, label, key_list=("hamming_weight_cell", "aa_leaf_identity_free", "aa_leaf_variance_high_first", "aa_leaf_variance_low_first")):
    rows = []
    for x in doc:
        if x["n_bad"] == 0:
            continue
        p = x["analysis"]["predictors"]
        dens = x["density"]
        cells = []
        for k in key_list:
            d = p[k]
            cells.append(" / ".join(pct(d[f"fn@flag<={r}"]) if d[f"fn@flag<={r}"] is not None else "—" for r in (2 * dens, 10 * dens, 0.5)))
        sb = p["best_single_bit"]
        rows.append(f"| {label(x)} | {x['n_bad']} | {dens:.3g} | {cells[0]} | {cells[1]} | {cells[2]} | {cells[3]} | {sb['fn']:.2f} (flag {sb['flag']:.2f}) |")
    return rows


out.append("\n### Table C — false-negative rates of candidate predictors (flag-rate budgets: ≤ 2·density(B) / ≤ 10·density(B) / ≤ 0.5; “—” = no threshold reaches that budget)\n")
out.append("| instance | |B| | density | Hamming weight | AA leaf identity (free) | AA leaf variance, high first (free) | AA leaf variance, low first (free) | best single bit (flag = its own rate) |")
out.append("|---|---|---|---|---|---|---|---|")
out += pred_rows(F["n3"]["analyses"], lambda x: f"Forrelation n=3 ({x['tree']['eps']}, {x['tree']['delta']}, {x['rule']})")
if os.path.exists(os.path.join(RES, "random.json")):
    Rn = J("random")
    for name, inst in Rn.items():
        out += pred_rows(inst["analyses"], lambda x, name=name: f"{name} ({x['tree']['eps']:.3g}, {x['tree']['delta']:.3g}, {x['rule']})")
if os.path.exists(os.path.join(RES, "small.json")):
    for x in J("small")["rows"]:
        pass
out.append("")
# ---------------- random stage ----------------
if os.path.exists(os.path.join(RES, "random.json")):
    Rn = J("random")
    out.append("### Table D — Haar-random T-query algorithms on N = 16 bits: the 96 grid trees\n")
    out.append("| instance | qubits | Var(p) | ε | δ | v₀/Var | rule | max depth | mean leaf depth | |B| | density | |{x: |p−mean|>ε}|/M |")
    out.append("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for name, inst in Rn.items():
        for x in inst["instances"]:
            out.append(f"| {name} | {inst['q']} | {inst['var']:.4g} | {x['eps']} | {x['delta']} | {x['v0_over_var']:.2f} | {x['rule']} | {x['max_depth']} | {x['mean_depth_leaf']:.2f} | {x['n_bad']} | {x['density']:.4g} | {x['frac_inputs_p_further_than_eps_from_mean']:.4g} |")
    out.append("\n### Table E — random algorithms, N = 16: structure of the non-empty bad sets (analyses at theorem-typical and near-transition parameters)\n")
    out.append("| instance (ε, δ, rule) | |B| | leaves (with bad) | XOR stabiliser | permutation stabiliser | Fourier mass / baseline (deg 1..4) | MC percentile of deg-2 mass among 200 random sets | q-cover min flag q = 1,2,3 (random median) | oracle AUC of |p − mean| |")
    out.append("|---|---|---|---|---|---|---|---|---|")
    for name, inst in Rn.items():
        for x in inst["analyses"]:
            a = x["analysis"]
            lbl = f"{name} ({x['tree']['eps']:.3g}, {x['tree']['delta']:.3g}, {x['rule']})"
            if x["n_bad"] == 0:
                out.append(f"| {lbl} | 0 | {x['tree']['n_leaves']} | — | — | — | — | — | — |")
                continue
            sig = a["signature_class_sizes"]
            perm = "trivial (16 distinct signatures)" if len(sig) == 16 else f"classes {sig}"
            cov = "; ".join(f"{c['best_flag_rate']:.3g} ({c['random_baseline_median']:.3g})" for c in a["predictors"]["covers"])
            ld = ", ".join(f"{d['ratio']:.2f}" for d in a["low_degree_fourier"])
            out.append(f"| {lbl} | {x['n_bad']} | {x['tree']['n_leaves']} ({a['n_leaves_with_bad']}) | {a['xor_translation_stabilizer_size']} | {perm} | {ld} | {a['fourier_mass_percentile']['2']:.2f} | {cov} | {x['oracle_auc_|p-mean|']:.3f} |")
    out.append("")
# ---------------- small N=8 ----------------
if os.path.exists(os.path.join(RES, "small.json")):
    S = J("small")["rows"]
    out.append("### Table F — N = 8 (256 inputs): EXACT permutation stabilisers (all 8! = 40320 permutations) and XOR stabilisers\n")
    out.append("| instance (ε, δ, rule) | v₀/Var | |B| | density | XOR stabiliser size | permutation stabiliser size (exact) | Fourier mass / baseline (deg 1..4) | q-cover min flag q = 1,2,3 (random-set median) | bad-input Hamming weights (count by weight 0..8) |")
    out.append("|---|---|---|---|---|---|---|---|---|")
    for x in S:
        lbl = f"{x['instance']} ({x['eps']:.3g}, {x['delta']:.3g}, {x['rule']})"
        if x["n_bad"] == 0:
            out.append(f"| {lbl} | {x['v0_over_var']:.2f} | 0 | 0 | — | — | — | — | — |")
            continue
        cov = "; ".join(f"{c[1]:.3g} ({c[2]:.3g})" for c in x["covers"])
        out.append(f"| {lbl} | {x['v0_over_var']:.2f} | {x['n_bad']} | {x['density']:.4g} | {x['xor_stab']} | {x['perm_stab_exact']} | {', '.join(str(v) for v in x['ld_ratios'])} | {cov} | {x['bad_weights']} |")
    out.append("")
# ---------------- RFS ----------------
Rs = J("rfs")
out.append("### Table G — RFS, height 2, block size 2 (N = 16): the BV algorithm on all inputs\n")
out.append("| quantity | value |\n|---|---|")
for k in ("n_promised", "density_promised", "brute_force_recount", "n_promised_f1", "n_nonpromised", "bv_exact_on_promised", "circuit_crosscheck_maxdiff",
          "n_nonpromised_p_gt_1_3", "frac_nonpromised_p_gt_1_3_among_nonpromised", "n_nonpromised_p_eq_1", "n_nonpromised_p_in_grey_zone"):
    out.append(f"| {k} | {Rs[k]} |")
out.append(f"| histogram of p on non-promised inputs (value: count) | {Rs['p_hist_nonpromised']} |")
out.append("\nCanonical trees on this p (T = 2):\n")
out.append("| ε | δ | v₀ | rule | max depth | leaves | |B_ε| | density | of which promised / non-promised | decision errors vs. the promise-respecting completion (0 off the promise) |")
out.append("|---|---|---|---|---|---|---|---|---|---|")
for x in Rs["instances"]:
    out.append(f"| {x['eps']} | {x['delta']} | {x['v0']:.4g} | {x['rule']} | {x['max_depth']} | {x['n_leaves']} | {x['n_bad']} | {x['density']:.4g} | {x['n_bad_promised']} / {x['n_bad_nonpromised']} | {x['n_err_vs_total_completion']} |")
out.append("")
# ---------------- Grover ----------------
G = J("grover16")
Msc = J("misc_exact")["grover_var"]
out.append("### Table H — Grover OR: acceptance polynomial and the canonical trees\n")
out.append("| N | K | m | T = m(K+1) | min_{w≥1} q(w) | Var(p) | Var(OR) = 2^{−N} |\n|---|---|---|---|---|---|---|")
for N in ("16", "64", "256", "1024"):
    v = Msc[N]
    out.append(f"| {N} | {v['K']} | {v['m']} | {v['T']} | {v['min_q_w_ge_1']:.4f} | {v['var_p']:.4g} | {v['var_OR']:.4g} |")
out.append("\nN = 16, exhaustive (trees over all 65536 inputs):\n")
out.append("| ε | δ | rule | max depth | leaves | |B_ε| | decision errors vs OR | K_thm |\n|---|---|---|---|---|---|---|---|")
for x in G["instances"]:
    out.append(f"| {x['eps']} | {x['delta']} | {x['rule']} | {x['max_depth']} | {x['n_leaves']} | {x['n_bad']} | {x['n_err_vs_f']} | {x['budget_K_theorem']:.2g} |")
out.append("\nN = 64, 256, 1024, exact symmetric DP (no sampling):\n")
out.append("| N | ε | δ | v₀ | v₀/Var(p) | tree | reachable states | max leaf depth | leaves with bad inputs | density(B_ε) |\n|---|---|---|---|---|---|---|---|---|---|")
D = J("grover_dp")
for N in ("64", "256", "1024"):
    for x in D[N]["instances"]:
        kind = "root stop" if x["n_reachable_states"] == 1 else "reads to the end"
        out.append(f"| {N} | {x['eps']} | {x['delta']} | {x['v0']:.3g} | {x['v0']/Msc[N]['var_p']:.2f} | {kind} | {x['n_reachable_states']} | {x['max_leaf_depth']} | {x['n_leaves_with_bad']} | {x['density_bad']:.3g} |")
out.append("")
# ---------------- sampling ----------------
Samp = J("forrelation_sampling")
out.append("### Table I — Forrelation at larger n by sampling: density of the root-stop bad set B = {‖Φ‖ > 2ε}\n")
out.append("| n | N = 2^{n+1} | samples | std(Φ)·2^{n/2} | max |Φ| observed | P(|Φ| > 0.1) | P(|Φ| > 0.2) | P(|Φ| > 0.6) | P(|Φ| > 1.0) |\n|---|---|---|---|---|---|---|---|---|")
for n in ("4", "5", "6", "7", "8", "10", "12"):
    v = Samp[n]
    out.append(f"| {n} | {v['N']} | {v['samples']} | {v['phi_std_times_2pow_n_over_2']:.4f} | {v['phi_absmax']:.4f} | {v['P_absPhi_gt_0.1']:.4g} | {v['P_absPhi_gt_0.2']:.4g} | {v['P_absPhi_gt_0.6']:.3g} | {v['P_absPhi_gt_1.0']:.3g} |")
out.append("")
# ---------------- relabel ----------------
if os.path.exists(os.path.join(RES, "relabel.json")):
    Rl = J("relabel")
    out.append("### Table J — covariance of the simulator under relabelings of the input coordinates (Forrelation n = 3, ε = 0.35, δ = 0.5, rule = max)\n")
    out.append(f"Root: Var(p) = {Rl['var_root']:.6g}; all 16 influences equal = {all(abs(i - Rl['inf_root'][0]) < 1e-12 for i in Rl['inf_root'])} (Inf_i = {Rl['inf_root'][0]:.6g}); total influence = {Rl['total_influence']:.6g}; degree = {Rl['degree']}.\n")
    out.append(f"Exact identity: max over all 256 assignments of the eight f-coordinates of |Var(p_ρ) − Var(p)| = {Rl['max_dev_var_after_fixing_all_f']:.2e}; same for the eight g-coordinates = {Rl['max_dev_var_after_fixing_all_g']:.2e}. "
               f"After fixing f, max_y Inf_{{G_y}} lies in [{Rl['inf_g_max_over_patterns'][0]:.4g}, {Rl['inf_g_max_over_patterns'][1]:.4g}] over the 256 f-patterns.\n")
    out.append("| relabeling π | |B| (original) | |B| (relabeled instance) | |{{y : π(y) ∈ B}}| | symmetric difference | covariant? | leaves (orig / relab.) | first three queries (orig / relab.) |")
    out.append("|---|---|---|---|---|---|---|---|")
    for x in Rl["permutation_tests"]:
        out.append(f"| {x['name']} | {x['n_bad_original']} | {x['n_bad_relabeled']} | {x['n_bad_pi_of_B']} | {x['n_symmetric_difference']} | {'yes' if x['covariant'] else 'no'} | {x['n_leaves_original']} / {x['n_leaves_relabeled']} | {x['first_queries_original']} / {x['first_queries_relabeled']} |")
    out.append("\n| translation x ↦ x ⊕ r | |B| (relabeled) | |{{y : y ⊕ r ∈ B}}| | symmetric difference | covariant? |\n|---|---|---|---|---|")
    for x in Rl["translation_tests"]:
        out.append(f"| r = {x['r']} | {x['n_bad_relabeled']} | {x['n_bad_xor_of_B']} | {x['n_symmetric_difference']} | {'yes' if x['covariant'] else 'no'} |")
    out.append("")
# ---------------- validate ----------------
V = J("validate")
out.append("### Table K — validation (results/validate.json)\n")
out.append("| check | result |\n|---|---|")
for k, v in V.items():
    if isinstance(v, dict):
        out.append(f"| {k} | {v} |")
out.append("")
print("\n".join(out))
