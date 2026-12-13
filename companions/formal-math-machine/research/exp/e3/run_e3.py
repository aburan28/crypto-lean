#!/usr/bin/env python3
"""E3 driver.  Usage: python3 run_e3.py <stage>   (stages: validate, forrelation, random, grover16, rfs,
forrelation_sampling, grover_dp).  Every stage appends to logs/<stage>.log and writes results/<stage>*.json"""
import os, sys, json, math, time, itertools, argparse
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import e3core as C

RES = os.path.join(HERE, "results")
LOGS = os.path.join(HERE, "logs")
os.makedirs(RES, exist_ok=True)
os.makedirs(LOGS, exist_ok=True)


class Log:
    def __init__(self, name):
        self.f = open(os.path.join(LOGS, name + ".log"), "a")
        self.t0 = time.time()

    def __call__(self, *a):
        s = " ".join(str(x) for x in a)
        print(f"[{time.strftime('%H:%M:%S')} +{time.time()-self.t0:7.1f}s] {s}", flush=True)
        self.f.write(s + "\n")
        self.f.flush()


def save(name, obj):
    path = os.path.join(RES, name + ".json")
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, default=lambda o: o.tolist() if hasattr(o, "tolist") else str(o))
    return path


def save_npz(name, **kw):
    np.savez_compressed(os.path.join(RES, name + ".npz"), **kw)


def run_instance(p, N, eps, delta, rule, name, rng, d=None, f=None, with_cover=(1, 2, 3), n_random_cover=40):
    t = C.aa_tree(p, N, eps, delta, rule=rule, d=d)
    S = t["S"]
    B = np.abs(S - p) > eps
    dec_S = S >= 0.5
    dec_p = p >= 0.5
    Err_dec = dec_S != dec_p
    out = dict(instance=name, rule=rule, tree=t["summary"], n_bad=int(B.sum()), density=float(B.mean()),
               n_err_decision_vs_majority=int(Err_dec.sum()), density_err_decision=float(Err_dec.mean()),
               budget_K_theorem=None)
    if f is not None:
        Err = dec_S != (f.astype(bool))
        out["n_err_decision_vs_f"] = int(Err.sum())
        out["density_err_vs_f"] = float(Err.mean())
        out["err_set_equals_bad_set"] = bool(np.array_equal(Err, B))
        out["err_minus_bad"] = int((Err & ~B).sum())
    ana, bh = C.analyze_bad_set(p, S, B, N, t, name, rng=rng, with_cover=with_cover, n_random_cover=n_random_cover)
    out["analysis"] = ana
    return out, t, B


# ==============================================================================================
def stage_validate():
    log = Log("validate")
    rng = np.random.default_rng(12345)
    rep = {}
    # 1. WHT / influence vs brute force
    for N in (4, 6):
        p = rng.random(1 << N)
        ph = C.walsh(p)
        err_rec = np.max(np.abs(ph @ C.hadamard_matrix(N) - p))        # p(x) = sum_S phat(S) chi_S(x)
        inf_wht = np.array([((ph ** 2) * (C.bits(N)[:, i] == 1)).sum() for i in range(N)])
        inf_bf = np.empty(N)
        for i in range(N):
            dif = p - p[np.arange(1 << N) ^ (1 << i)]
            inf_bf[i] = np.mean(dif ** 2) / 4
        rep[f"wht_N{N}"] = dict(recon_err=float(err_rec), influence_max_abs_diff=float(np.max(np.abs(inf_wht - inf_bf))),
                                var_err=float(abs(ph[C.bits(N).sum(1) > 0].dot(ph[C.bits(N).sum(1) > 0]) - p.var())))
    log("WHT/influence checks", rep)
    # 2. Forrelation circuit vs closed form, degree <= 2T
    for n in (1, 2, 3):
        N = 1 << (n + 1)
        S_ = C.sgn_table(N)
        half = 1 << n
        F, G = S_[:, :half], S_[:, half:]
        p_circ = C.forrelation_circuit(F, G, n)
        p_cf, phi = C.forrelation_closed(F, G, n)
        ph = C.walsh(p_circ)
        deg = C.bits(N).sum(1)
        rep[f"forrelation_n{n}"] = dict(N=N, max_abs_diff_circuit_vs_closed=float(np.max(np.abs(p_circ - p_cf))),
                                        p_min=float(p_circ.min()), p_max=float(p_circ.max()),
                                        var=float(p_circ.var()),
                                        degree=int(deg[np.abs(ph) > 1e-9].max()),
                                        frac_absPhi_ge_half=float(np.mean(np.abs(phi) >= 0.5)),
                                        frac_absPhi_ge_1_3=float(np.mean(np.abs(phi) >= 1/3)),
                                        frac_absPhi_le_1_10=float(np.mean(np.abs(phi) <= 0.1)),
                                        phi_std=float(phi.std()), phi_std_times_2pow_n_over_2=float(phi.std() * 2 ** (n / 2)))
    log("Forrelation checks", rep)
    # 3. Grover circuit vs closed form
    for n in (2, 3, 4):
        N = 1 << n
        Xb = C.bits(N)
        maxJ = 3
        pc = C.grover_tables(Xb, n, maxJ)
        w = Xb.sum(1)
        pcf = C.grover_closed(w, N, maxJ).T
        rep[f"grover_n{n}"] = dict(N=N, max_abs_diff=float(np.max(np.abs(pc - pcf))))
    log("Grover checks", {k: v for k, v in rep.items() if k.startswith("grover")})
    # 4. random T-query algorithms: degree <= 2T, p in [0,1]
    for T in (1, 2):
        N = 16
        na = 4
        q = na + 2
        Us = [C.haar_unitary(q, rng) for _ in range(T + 1)]
        p = C.simulate_queries(C.sgn_table(N), Us, q, na)
        ph = C.walsh(p)
        deg = C.bits(N).sum(1)
        rep[f"random_T{T}"] = dict(p_min=float(p.min()), p_max=float(p.max()), var=float(p.var()),
                                   degree=int(deg[np.abs(ph) > 1e-9].max()),
                                   total_influence=float(sum(((ph ** 2) * (C.bits(N)[:, i] == 1)).sum() for i in range(N))))
    log("random-algorithm checks", {k: v for k, v in rep.items() if k.startswith("random")})
    # 5. tree sanity on tiny N: exhaustive check of leaf assignment and that every leaf has Var <= v0
    N = 6
    p = rng.random(1 << N)
    t = C.aa_tree(p, N, 0.1, 0.25, rule="max")
    ok = all((nd["children"] is None) or (nd["var"] > t["summary"]["v0"]) for nd in t["nodes"])
    ok2 = all((nd["children"] is not None) or (nd["var"] <= t["summary"]["v0"]) or (len(nd["free"]) == 0) for nd in t["nodes"])
    B = np.abs(t["S"] - p) > 0.1
    rep["tree_sanity"] = dict(internal_nodes_have_var_above_v0=bool(ok), leaves_below_v0=bool(ok2), density=float(B.mean()),
                              delta=0.25, max_depth=t["summary"]["max_depth"])
    log("tree sanity", rep["tree_sanity"])
    # 6. theorem constants
    rep["constants"] = dict(C_TT=C.C_TT)
    # 7. coordinate-choice checks of the tree builder (regression test for the axis/index mapping)
    N = 6
    S_ = C.sgn_table(N)
    X = lambda i: S_[:, i].astype(np.float64)
    chk = {}
    p = 0.5 + 0.25 * X(N - 1)                           # only the LAST coordinate matters
    t = C.aa_tree(p, N, 0.1, 0.1, rule="max")
    chk["only_last_coordinate_matters__root_queries"] = t["nodes"][0]["chosen"]
    chk["only_last_coordinate_matters__ok"] = (t["nodes"][0]["chosen"] == N - 1 and t["summary"]["n_leaves"] == 2
                                               and float((np.abs(t["S"] - p) > 0.1).mean()) == 0.0)
    p = 0.5 + 0.2 * X(0) + 0.1 * X(1) + 0.2 * X(2)        # tie between coordinates 0 and 2
    t = C.aa_tree(p, N, 0.1, 0.1, rule="max")
    chk["tie_0_and_2__max_rule_queries"] = t["nodes"][0]["chosen"]
    chk["tie_0_and_2__max_rule_ok"] = (t["nodes"][0]["chosen"] == 0)
    t = C.aa_tree(p, N, 0.3, 0.5, rule="first", d=2)      # w0 = C_TT*(0.0225)^2.5/64 ~ 1.4e-8 : all qualify -> first = 0
    chk["first_rule_all_qualify__queries"] = t["nodes"][0]["chosen"]
    chk["first_rule_all_qualify_ok"] = (t["nodes"][0]["chosen"] == 0)
    p = 0.5 + 0.49 * X(2) + 0.001 * X(0) + 0.001 * X(1)      # Inf_2 = 0.2401, Inf_0 = Inf_1 = 1e-6
    eps, delta, dpar = 0.632, 1.0, 1
    v0 = eps ** 2 * delta / 2
    w0 = C.C_TT * v0 ** 2.5 / dpar ** 6                        # ~1.4e-6: between 1e-6 and 0.2401
    t = C.aa_tree(p, N, eps, delta, rule="first", d=dpar)
    chk["only_coord_2_qualifies__v0"] = v0
    chk["only_coord_2_qualifies__w0"] = w0
    chk["only_coord_2_qualifies__var_p"] = float(p.var())
    chk["only_coord_2_qualifies__queries"] = t["nodes"][0]["chosen"]
    chk["only_coord_2_qualifies_ok"] = bool(1e-6 < w0 < 0.2401 and v0 < p.var() and t["nodes"][0]["chosen"] == 2)
    # brute-force influence check at EVERY internal node of a tree on a random polynomial
    p = rng.random(1 << N)
    t = C.aa_tree(p, N, 0.1, 0.25, rule="max")
    worst = 0.0
    ok_choice = True
    for nd in t["nodes"]:
        if nd["children"] is None:
            continue
        fv = dict(nd["fixed"])
        base = sum(v << i for i, v in fv.items())
        free = list(nd["free"])
        sub = p[C.subcube_idx(free, base)].reshape([2] * len(free))
        k = len(free)
        # brute force: axis a <-> position bit (k-1-a) in C order
        for a, coord in enumerate(free):
            ax = k - 1 - a
            w = np.moveaxis(sub, ax, 0)
            ibf = float(((w[0] - w[1]) ** 2).mean()) / 4
            if coord == nd["chosen"]:
                worst = max(worst, abs(ibf - nd["inf_chosen"]) / max(ibf, 1e-300))
        ibf_all = []
        for a in range(k):
            w = np.moveaxis(sub, k - 1 - a, 0)
            ibf_all.append(float(((w[0] - w[1]) ** 2).mean()) / 4)
        ibf_all = np.array(ibf_all)
        if abs(ibf_all.max() - nd["infmax"]) > 1e-9 or abs(ibf_all.min() - nd["infmin"]) > 1e-9:
            ok_choice = False
        if nd["inf_chosen"] < ibf_all.max() - 1e-12:
            ok_choice = False
        if nd["inf_chosen"] <= nd["infmin"] + 1e-12 and k > 1:
            # chosen must be the smallest index among argmax
            if nd["chosen"] != int(min(free[a] for a in range(k) if ibf_all[a] >= ibf_all.max() - 1e-12)):
                ok_choice = False
    chk["random_poly_tree__max_rel_err_of_chosen_influence_vs_bruteforce"] = worst
    chk["random_poly_tree__internal_nodes_checked"] = int(sum(1 for nd in t["nodes"] if nd["children"] is not None))
    chk["random_poly_tree__all_nodes_consistent_with_bruteforce"] = bool(ok_choice)
    rep["tree_choice_checks"] = chk
    log("tree choice checks", chk)
    save("validate", rep)
    log("done")


# ==============================================================================================
def stage_forrelation():
    log = Log("forrelation")
    rng = np.random.default_rng(2026)
    grid = [(e, d) for e in (0.05, 0.1, 0.2, 0.3, 0.35, 0.4, 0.5) for d in (0.01, 0.05, 0.1, 0.25, 0.5)]
    allres = {}
    for n in (1, 2, 3):
        N = 1 << (n + 1)
        half = 1 << n
        S_ = C.sgn_table(N)
        F, G = S_[:, :half], S_[:, half:]
        p = C.forrelation_circuit(F, G, n)
        _, phi = C.forrelation_closed(F, G, n)
        M = 1 << N
        T = 2
        log(f"== Forrelation n={n} N={N}: var={p.var():.6g}  P(|Phi|>=1/2)={np.mean(np.abs(phi) >= 0.5):.6g}  P(|Phi|>=1/3)={np.mean(np.abs(phi) >= 1/3):.6g}")
        save_npz(f"forrelation_n{n}_p", p=p, phi=phi)
        inst = []
        for (eps, delta) in grid:
            for rule in (("max", "first") if N == 16 else ("max",)):
                t = C.aa_tree(p, N, eps, delta, rule=rule, d=2 * T)
                S = t["S"]
                B = np.abs(S - p) > eps
                dec = (S >= 0.5) != (p >= 0.5)
                K = (4 * T) ** 8 * eps ** -14 * delta ** -8
                rec = dict(eps=eps, delta=delta, rule=rule, v0=t["summary"]["v0"], w0=t["summary"]["w0"],
                           max_depth=t["summary"]["max_depth"], n_leaves=t["summary"]["n_leaves"],
                           n_nodes=t["summary"]["n_nodes"], min_infmax_over_w0=t["summary"]["min_infmax_over_w0"],
                           min_infchosen_over_w0=t["summary"]["min_infchosen_over_w0"],
                           density=float(B.mean()), n_bad=int(B.sum()), density_err_decision=float(dec.mean()),
                           budget_K_theorem=K, root_var=t["summary"]["var_root"], root_mean=t["summary"]["mean_root"],
                           frac_root_stop=t["summary"]["n_leaves"] == 1,
                           query_order=[nd["chosen"] for nd in t["nodes"] if nd["chosen"] is not None][:N + 1])
                # relation of B to the "promised" (large-|Phi|) inputs
                rec["bad_absPhi_min"] = float(np.abs(phi[B]).min()) if B.any() else None
                rec["bad_absPhi_max"] = float(np.abs(phi[B]).max()) if B.any() else None
                rec["bad_all_have_absPhi_gt_2eps"] = bool(B.any() and (np.abs(phi[B]) > 2 * eps - 1e-9).all())
                rec["n_inputs_absPhi_gt_2eps"] = int((np.abs(phi) > 2 * eps).sum())
                rec["bad_equals_inputs_absPhi_gt_2eps"] = bool(rec["n_bad"] == rec["n_inputs_absPhi_gt_2eps"])
                inst.append(rec)
                fmt = lambda v: "n/a" if v is None else f"{v:.3g}"
                log(f"  eps={eps:<5} delta={delta:<5} rule={rule:<5} v0={rec['v0']:.4g} depth={rec['max_depth']:>2} leaves={rec['n_leaves']:>5} "
                    f"|B|={rec['n_bad']:>6} dens={rec['density']:.3g} (delta={delta})  err_dec={rec['density_err_decision']:.3g} "
                    f"K_thm={K:.2g} infmax/w0>={fmt(rec['min_infmax_over_w0'])} rootvar={rec['root_var']:.3g} "
                    f"B=={{|Phi|>2eps}}:{rec['bad_equals_inputs_absPhi_gt_2eps']} |Phi|>2eps:{rec['n_inputs_absPhi_gt_2eps']}")
        allres[f"n{n}"] = dict(N=N, var=float(p.var()), mean=float(p.mean()),
                               phi_std=float(phi.std()), phi_std_scaled=float(phi.std() * 2 ** (n / 2)),
                               P_absPhi_ge={str(th): float(np.mean(np.abs(phi) >= th)) for th in (0.1, 0.2, 1/3, 0.5, 0.7, 0.9, 0.99)},
                               instances=inst)
        # full structure analysis for a few parameter choices
        analyses = []
        for (eps, delta, rule) in (((0.35, 0.5, "max"), (0.3, 0.5, "max"), (0.5, 0.5, "max"), (0.1, 0.1, "max"), (0.35, 0.5, "first")) if N == 16 else ((0.1, 0.1, "max"), (0.2, 0.5, "max"), (0.5, 0.5, "max"), (0.5, 0.1, "max"))):
            out, t, B = run_instance(p, N, eps, delta, rule, f"forrelation_n{n}_eps{eps}_delta{delta}_{rule}", rng, d=2 * T,
                                     with_cover=(1, 2, 3), n_random_cover=20 if N == 16 else 100)
            out["budget_K_theorem"] = (4 * T) ** 8 * eps ** -14 * delta ** -8
            analyses.append(out)
            log(f"  [analysis] eps={eps} delta={delta} rule={rule}: |B|={out['n_bad']} xor-stab={out['analysis'].get('xor_translation_stabilizer_size')} "
                f"sigclasses={out['analysis'].get('signature_class_sizes')} perm-stab={out['analysis'].get('permutation_stabilizer_size_exact', 'n/a')} "
                f"LD-Fourier ratios={[round(x['ratio'], 2) for x in out['analysis']['low_degree_fourier']]}")
        allres[f"n{n}"]["analyses"] = analyses
        save("forrelation", allres)
    log("done")


# ==============================================================================================
def stage_random():
    """Generic baseline: Haar-random T-query quantum query algorithms on N=16 bits (no associated total
    function; only the acceptance-probability approximation task is defined).  Exhaustive over all 2^16
    inputs."""
    log = Log("random")
    rng = np.random.default_rng(777)
    N = 16
    na = 4
    grid = [(0.1, 0.1), (0.1, 0.5), (0.2, 0.5)]
    allres = {}
    for (T, wextra, seed) in ((1, 0, 1), (1, 0, 2), (1, 2, 1), (2, 0, 1), (2, 2, 1)):
        if True:
                q = na + wextra
                r = np.random.default_rng(1000 * T + 10 * wextra + seed)
                Us = [C.haar_unitary(q, r) for _ in range(T + 1)]
                p = C.simulate_queries(C.sgn_table(N), Us, q, na)
                name = f"random_T{T}_w{wextra}_s{seed}"
                save_npz(name + "_p", p=p)
                var = float(p.var())
                log(f"== {name}: q={q} var={var:.5g} mean={p.mean():.4g} min={p.min():.3g} max={p.max():.3g}")
                inst = []
                for (eps, delta) in grid:
                    for rule in ("max", "first"):
                        t = C.aa_tree(p, N, eps, delta, rule=rule, d=2 * T)
                        S = t["S"]
                        B = np.abs(S - p) > eps
                        dec = (S >= 0.5) != (p >= 0.5)
                        K = (4 * T) ** 8 * eps ** -14 * delta ** -8
                        rec = dict(eps=eps, delta=delta, rule=rule, v0=t["summary"]["v0"], v0_over_var=t["summary"]["v0"] / var,
                                   max_depth=t["summary"]["max_depth"], mean_depth_leaf=t["summary"]["mean_depth_leaf"],
                                   min_depth_leaf=t["summary"]["min_depth_leaf"], n_leaves=t["summary"]["n_leaves"], n_nodes=t["summary"]["n_nodes"],
                                   min_infmax_over_w0=t["summary"]["min_infmax_over_w0"], min_infchosen_over_w0=t["summary"]["min_infchosen_over_w0"],
                                   density=float(B.mean()), n_bad=int(B.sum()), density_err_decision=float(dec.mean()), budget_K_theorem=K,
                                   root_var=var, frac_inputs_p_further_than_eps_from_mean=float((np.abs(p - p.mean()) > eps).mean()))
                        inst.append(rec)
                        fmt = lambda v: "n/a" if v is None else f"{v:.3g}"
                        log(f"  eps={eps:<5} delta={delta:<5} rule={rule:<5} v0/Var={rec['v0_over_var']:.3f} depth={rec['max_depth']:>2} (mean leaf depth {rec['mean_depth_leaf']:.2f}) "
                            f"leaves={rec['n_leaves']:>6} |B|={rec['n_bad']:>6} dens={rec['density']:.3g} (delta={delta}) err_dec={rec['density_err_decision']:.3g} "
                            f"infmax/w0>={fmt(rec['min_infmax_over_w0'])}  |p-mean|>eps: {rec['frac_inputs_p_further_than_eps_from_mean']:.3g}")
                # structure analyses: theorem-typical parameters, and v0 placed just below Var(p)
                eps_a = 0.2 if var > 0.006 else 0.15
                combos = [(0.1, 0.1, "max")]
                for fr in (0.5, 0.8, 0.95):
                    v0 = fr * var
                    dl = 2 * v0 / eps_a ** 2
                    if dl <= 1.0:
                        combos.append((eps_a, dl, "max"))
                        if fr == 0.95:
                            combos.append((eps_a, dl, "first"))
                analyses = []
                for (eps, delta, rule) in combos:
                    out, t, B = run_instance(p, N, eps, delta, rule, f"{name}_eps{eps:.3g}_delta{delta:.3g}_{rule}", rng, d=2 * T,
                                             with_cover=(1, 2, 3), n_random_cover=20)
                    out["budget_K_theorem"] = (4 * T) ** 8 * eps ** -14 * delta ** -8
                    out["eps_a"] = eps
                    a = out["analysis"]
                    if out["n_bad"] > 0:
                        dev = np.abs(p - p.mean())
                        # rank AUC of the (non-cheap) oracle statistic |p - mean| for membership in B
                        o = np.argsort(dev)
                        ranks = np.empty(len(dev))
                        ranks[o] = np.arange(1, len(dev) + 1)
                        auc = (ranks[B].sum() - out["n_bad"] * (out["n_bad"] + 1) / 2) / (out["n_bad"] * (len(dev) - out["n_bad"]))
                        out["oracle_auc_|p-mean|"] = float(auc)
                        out["bad_p_min"] = float(p[B].min())
                        out["bad_p_max"] = float(p[B].max())
                    analyses.append(out)
                    if out["n_bad"] == 0:
                        log(f"  [analysis] eps={eps:.3g} delta={delta:.3g} rule={rule}: |B|=0 (depth {out['tree']['max_depth']}, leaves {out['tree']['n_leaves']})")
                        continue
                    pr = a["predictors"]
                    log(f"  [analysis] eps={eps:.3g} delta={delta:.3g} rule={rule}: |B|={out['n_bad']} dens={out['density']:.3g} leaves={out['tree']['n_leaves']} "
                        f"(bad in {a['n_leaves_with_bad']}) xor-stab={a.get('xor_translation_stabilizer_size')} sigclasses={a.get('signature_class_sizes')} "
                        f"transp={a.get('transpositions_preserving_B')} randperm={a.get('random_permutations_preserving_B')}/{a.get('random_permutations_tested')} "
                        f"oracleAUC={out['oracle_auc_|p-mean|']:.3f} p-range of bad=[{out['bad_p_min']:.3f},{out['bad_p_max']:.3f}]")
                    log(f"      LD-Fourier mass ratios={[round(x['ratio'], 3) for x in a['low_degree_fourier']]} "
                        f"max/baseline={[round(x['max_over_baseline'], 2) for x in a['low_degree_fourier']]} "
                        f"MC percentiles mass={a.get('fourier_mass_percentile')} max={a.get('fourier_max_percentile')}")
                    log(f"      weight-cell FN={pr['hamming_weight_cell']}")
                    log(f"      leaf-id FN={pr['aa_leaf_identity_free']}")
                    log(f"      leafvar high-first FN={pr['aa_leaf_variance_high_first']}")
                    log(f"      leafvar low-first FN={pr['aa_leaf_variance_low_first']}")
                    log(f"      best single bit={pr['best_single_bit']}")
                    for cv in pr["covers"]:
                        fns = [C.fn_at(np.array(cv["frontier"]["flag"]), np.array(cv["frontier"]["fn"]), rr) for rr in (2 * out["density"], 10 * out["density"], 0.1, 0.5)]
                        log(f"      q={cv['q']} cover: min flag rate (zero FN)={cv['best_flag_rate']:.4g} coords={cv['best_coords']} "
                            f"random-set baseline median={cv['random_baseline_median']:.4g} (n={len(cv['random_baseline_min_flag'])}) "
                            f"FN@flag<=2dens,10dens,0.1,0.5: {[round(v, 3) if v is not None else None for v in fns]}")
                    log(f"      top bad leaves (depth,size,bad,frac_bad,var): {[(d['depth'], d['size'], d['bad'], round(d['frac_bad'], 3), '%.2g' % d['var']) for d in a['bad_per_leaf'][:6]]}")
                    log(f"      leaf depth hist={a['leaf_depth_hist']}  bad weight hist={a['bad_weight_hist']}")
                allres[name] = dict(T=T, seed=seed, wextra=wextra, q=q, var=var, instances=inst, analyses=analyses)
                save("random", allres)
    log("done")


# ==============================================================================================
def stage_grover16():
    """Grover OR on N=16 (T ~ N/2: NOT in the regime T << N; included to exhibit how B depends on the
    tie-breaking rule rather than on f or p)."""
    log = Log("grover16")
    rng = np.random.default_rng(99)
    N = 16
    n = 4
    Xb = C.bits(N)
    w = Xb.sum(1)
    K = int(math.floor(math.pi / 4 * math.sqrt(N)))
    pc = C.grover_tables(Xb, n, K)                     # (M, K+1)
    p1 = pc.mean(1)                                    # BBHT: j uniform in {0..K}
    T = K + 1
    m = 1
    while (1 - (1 - p1[w >= 1]) ** m).min() < 2 / 3 and m < 12:
        m += 1
    p = np.where(w == 0, 0.0, 1 - (1 - p1) ** m)
    log(f"K={K} m={m} T=m(K+1)={m*T} min p(w>=1)={p[w >= 1].min():.4f} p(0)={p[0]} p(1)={p[1]:.4f} p(2)={p[2]:.4f}")
    save_npz("grover16_p", p=p)
    f = (w >= 1).astype(float)
    res = dict(N=N, K=K, m=m, T=m * T, p_by_weight=[float(p[w == k][0]) for k in range(N + 1)], instances=[], analyses=[])
    order = rng.permutation(N)
    for (eps, delta, rule) in ((0.1, 0.1, "max"), (0.1, 0.1, "maxord"), (0.1, 0.1, "first"), (0.2, 0.1, "max"), (0.1, 0.5, "max")):
        t = C.aa_tree(p, N, eps, delta, rule=rule, d=2 * m * T, order=order)
        S = t["S"]
        B = np.abs(S - p) > eps
        Err = (S >= 0.5) != (f > 0.5)
        Kthm = (4 * m * T) ** 8 * eps ** -14 * delta ** -8
        rec = dict(eps=eps, delta=delta, rule=rule, v0=t["summary"]["v0"], max_depth=t["summary"]["max_depth"], n_leaves=t["summary"]["n_leaves"],
                   density=float(B.mean()), n_bad=int(B.sum()), density_err_vs_f=float(Err.mean()), n_err_vs_f=int(Err.sum()),
                   budget_K_theorem=Kthm, min_infmax_over_w0=t["summary"]["min_infmax_over_w0"],
                   query_order_root=[nd["chosen"] for nd in t["nodes"] if nd["chosen"] is not None][:N])
        res["instances"].append(rec)
        log(f"  eps={eps} delta={delta} rule={rule:<6} depth={rec['max_depth']} leaves={rec['n_leaves']} |B|={rec['n_bad']} dens={rec['density']:.4g} "
            f"err_vs_f={rec['density_err_vs_f']:.4g} K_thm={Kthm:.3g}")
        # B as a set: describe in terms of (prefix pattern, weight)
        L = t["leafid"]
        nodes = t["nodes"]
        desc = []
        for l in t["leaves"]:
            msk = L == l
            nb = int((B & msk).sum())
            if nb > 0:
                fixed = dict(nodes[l]["fixed"])
                desc.append(dict(fixed={str(k): int(v) for k, v in fixed.items()}, size=int(msk.sum()), bad=nb,
                                 bad_weights=sorted(set(w[B & msk].tolist())), mean=nodes[l]["mean"], var=nodes[l]["var"]))
        res["analyses"].append(dict(rule=rule, eps=eps, delta=delta, bad_leaf_description=desc[:12], n_leaves_with_bad=len(desc)))
        log(f"      leaves with bad inputs: {len(desc)}; first: {desc[:3]}")
    save("grover16", res)
    log("done")


# ==============================================================================================
def stage_rfs():
    """Recursive Fourier Sampling, height 2, block size n=2 (16 input bits): promised-set density and the
    acceptance probability of the Bernstein-Vazirani algorithm on ALL inputs.

    Oracle A: ({0,1}^2)^2 -> {0,1}, A[x1, y] at bit index x1*4 + y.  g(s) = s1 OR s2 (not a parity).
    Promise: for every x1, A[x1, .] is linear with secret s_{x1}, and g(s_{x1}) = s . x1 (mod 2) for a
    secret s.  Task: output g(s).  BV algorithm (T = 2 queries): Fourier-sample blocks x1 = e_0 and e_1,
    set shat_j = g(y_j), output g(shat)."""
    log = Log("rfs")
    rng = np.random.default_rng(5)
    nb_ = 2
    B_ = 1 << nb_
    N = B_ * B_
    M = 1 << N
    Xb = C.bits(N).astype(bool)
    Asgn = 1 - 2 * Xb.reshape(M, B_, B_).astype(np.int64)        # (+-1)^A[x1,y]
    g = lambda s: (s[..., 0] | s[..., 1])
    H2 = C.hadamard_matrix(nb_).astype(np.int64)
    # promise check: block x1 linear with secret s  <=>  (+-1)^A[x1,.] == Hadamard row s
    lin = np.zeros((M, B_), dtype=bool)
    s_of = -np.ones((M, B_), dtype=np.int64)
    for x1 in range(B_):
        blk = Asgn[:, x1, :]
        for s in range(B_):
            match = np.all(blk == H2[s][None, :], axis=1)
            lin[match, x1] = True
            s_of[match, x1] = s
    allin = lin.all(1)
    gs = np.where(allin[:, None], g((s_of[:, :, None] >> np.arange(nb_)) & 1), 0)   # g(s_{x1}), (M, B_)
    cons = np.zeros(M, dtype=bool)
    ans = -np.ones(M, dtype=np.int64)
    xbits = np.array([(x1 >> np.arange(nb_)) & 1 for x1 in range(B_)])               # (B_, nb_)
    for s in range(B_):
        ip = (((s >> np.arange(nb_)) & 1) @ xbits.T) & 1                             # s . x1 mod 2
        ok = np.all(gs == ip[None, :], axis=1) & allin
        cons |= ok
        ans[ok] = g(np.array([(s >> k) & 1 for k in range(nb_)]))
    f_total = np.where(cons, ans, 0)            # canonical total completion: 0 off the promise
    # independent brute-force recount of the promised set (pure Python, mod-2 inner products via popcount)
    cnt = 0
    cnt1 = 0
    for m in np.nonzero(allin)[0]:
        ss = s_of[m]
        for s in range(B_):
            good = True
            for x1 in range(B_):
                if int(g(np.array([(ss[x1] >> k) & 1 for k in range(nb_)]))) != bin(s & x1).count("1") % 2:
                    good = False
            if good:
                cnt += 1
                cnt1 += int(g(np.array([(s >> k) & 1 for k in range(nb_)])))
    n_prom_f1 = int(((f_total == 1) & cons).sum())
    log(f"N={N}: promised inputs = {cons.sum()} / {M} = {cons.mean():.6g} (brute-force recount {cnt}); "
        f"promised with f=1: {n_prom_f1} (brute-force recount {cnt1}); oracles with all four blocks linear: {allin.sum()}")
    # BV algorithm: Fourier sampling of block e_j (1 query each); y_j ~ |What(A[e_j,.])|^2 / 4
    Hf = H2.astype(np.float64)
    samp = []
    for j in range(nb_):
        blk = Asgn[:, 1 << j, :].astype(np.float64)
        amp = (blk @ Hf.T) / B_
        samp.append(amp ** 2)
    gy = np.array([g(np.array([(y >> k) & 1 for k in range(nb_)])) for y in range(B_)], dtype=float)
    gg = np.array([[max(gy[a], gy[b]) for b in range(B_)] for a in range(B_)], dtype=float)   # g(shat_0, shat_1) = OR
    p = np.einsum('ma,mb,ab->m', samp[0], samp[1], gg)
    # cross-check with an explicit two-qubit circuit simulation (H^2, phase oracle, H^2, measure) on random inputs
    P2 = np.kron([[1, 1], [1, -1]], [[1, 1], [1, -1]]) / 2.0
    e0 = np.array([1, 0, 0, 0], dtype=np.complex128)
    maxdiff = 0.0
    for m in rng.choice(M, 500, replace=False):
        q = []
        for j in range(nb_):
            st = P2 @ e0
            st = st * Asgn[m, 1 << j, :]
            st = P2 @ st
            q.append(np.abs(st) ** 2)
        pc = (q[0] * gy).sum() + (q[0] * (1 - gy)).sum() * (q[1] * gy).sum()
        maxdiff = max(maxdiff, abs(pc - p[m]))
    log(f"BV algorithm: exact on promised inputs (max |p - f| = {np.abs(p[cons] - f_total[cons]).max():.3g}); "
        f"circuit cross-check on 500 random inputs: max diff {maxdiff:.2e}")
    nonp = ~cons
    grey = nonp & (p > 1 / 3) & (p < 2 / 3)
    bad_nonpromised = nonp & (p > 1 / 3)
    hist = np.unique(np.round(p[nonp], 6), return_counts=True)
    rep = dict(N=N, n_promised=int(cons.sum()), density_promised=float(cons.mean()), brute_force_recount=int(cnt),
               n_promised_f1=n_prom_f1,
               n_nonpromised=int(nonp.sum()),
               bv_exact_on_promised=float(np.abs(p[cons] - f_total[cons]).max()),
               circuit_crosscheck_maxdiff=float(maxdiff),
               p_hist_nonpromised={str(k): int(v) for k, v in zip(*hist)},
               n_nonpromised_p_gt_1_3=int(bad_nonpromised.sum()),
               frac_nonpromised_p_gt_1_3=float(bad_nonpromised.mean()),
               frac_nonpromised_p_gt_1_3_among_nonpromised=float(bad_nonpromised.sum() / nonp.sum()),
               n_nonpromised_p_in_grey_zone=int(grey.sum()),
               n_nonpromised_p_eq_1=int((nonp & (p > 1 - 1e-12)).sum()))
    log({k: v for k, v in rep.items() if k != "p_hist_nonpromised"})
    log("p histogram on non-promised:", rep["p_hist_nonpromised"])
    save_npz("rfs_p", p=p, f_total=f_total, promised=cons)
    # AA simulator on this p (acceptance-probability approximation), grid
    T = 2
    inst = []
    for (eps, delta) in ((0.1, 0.1), (0.2, 0.1), (0.1, 0.5), (0.3, 0.5), (0.4, 0.5)):
        for rule in ("max", "first"):
            t = C.aa_tree(p, N, eps, delta, rule=rule, d=2 * T)
            S = t["S"]
            Bb = np.abs(S - p) > eps
            Err = (S >= 0.5) != (f_total > 0.5)
            rec = dict(eps=eps, delta=delta, rule=rule, v0=t["summary"]["v0"], max_depth=t["summary"]["max_depth"], n_leaves=t["summary"]["n_leaves"],
                       n_bad=int(Bb.sum()), density=float(Bb.mean()), n_err_vs_total_completion=int(Err.sum()),
                       density_err_vs_total_completion=float(Err.mean()),
                       n_bad_promised=int((Bb & cons).sum()), n_bad_nonpromised=int((Bb & nonp).sum()),
                       n_bad_nonpromised_p_gt_1_3=int((Bb & bad_nonpromised).sum()),
                       root_var=t["summary"]["var_root"],
                       budget_K_theorem=(4 * T) ** 8 * eps ** -14 * delta ** -8)
            inst.append(rec)
            log(f"  eps={eps} delta={delta} rule={rule}: v0={rec['v0']:.4g} rootvar={rec['root_var']:.4g} depth={rec['max_depth']} leaves={rec['n_leaves']} "
                f"|B|={rec['n_bad']} dens={rec['density']:.4g} (promised {rec['n_bad_promised']}, non-promised {rec['n_bad_nonpromised']})  "
                f"err vs total completion={rec['n_err_vs_total_completion']}")
    rep["instances"] = inst
    save("rfs", rep)
    log("done")


# ==============================================================================================
def stage_forrelation_sampling():
    log = Log("forrelation_sampling")
    rng = np.random.default_rng(31337)
    res = {}
    for n in (4, 5, 6, 7, 8, 10, 12):
        k = 1 << n
        S = 200000 if n <= 8 else 50000
        chunk = min(S, max(1, (1 << 22) // k))
        phi = []
        for s in range(0, S, chunk):
            e = min(S, s + chunk)
            G = rng.integers(0, 2, size=(e - s, k)) * 2 - 1
            F = rng.integers(0, 2, size=(e - s, k)) * 2 - 1
            HG = C.walsh_last_axes(G.reshape([e - s] + [2] * n), n).reshape(e - s, k)
            phi.append(np.einsum('bi,bi->b', F.astype(np.float64), HG) / (k * math.sqrt(k)))
        phi = np.concatenate(phi)
        res[str(n)] = dict(N=2 * k, samples=S, phi_std=float(phi.std()), phi_std_times_2pow_n_over_2=float(phi.std() * 2 ** (n / 2)),
                          phi_absmax=float(np.abs(phi).max()),
                          **{f"P_absPhi_gt_{th}": float(np.mean(np.abs(phi) > th)) for th in (0.1, 0.2, 0.6, 1.0, 1.99)})
        log(f"n={n:2d} N={2*k:>5}: std(Phi)*2^(n/2) = {res[str(n)]['phi_std_times_2pow_n_over_2']:.4f}  max|Phi|={res[str(n)]['phi_absmax']:.4f}  "
            + "  ".join(f"P(|Phi|>{th})={res[str(n)][f'P_absPhi_gt_{th}']:.3g}" for th in (0.1, 0.2, 0.6, 1.0)))
    save("forrelation_sampling", res)
    log("done")


# ==============================================================================================
def grover_poly(N, m=None):
    """BBHT Grover polynomial q(w) on N bits with m repetitions (accept if any run returns a 1-bit)."""
    K = int(math.floor(math.pi / 4 * math.sqrt(N)))
    w = np.arange(N + 1)
    pj = C.grover_closed(w, N, K)                    # (K+1, N+1)
    p1 = pj.mean(0)
    if m is None:
        m = 1
        while (1 - (1 - p1[1:]) ** m).min() < 2 / 3:
            m += 1
    q = np.where(w == 0, 0.0, 1 - (1 - p1) ** m)
    return q, K, m, p1


def stage_grover_dp():
    """Grover OR in the regime T << N: exact symmetric dynamic programme of the AA tree over states
    (k = number of queried coordinates, b = ones among them).  Every state is a leaf iff Var(p_rho) <= v0
    (or k = N); otherwise its children are (k+1, b) and (k+1, b+1).  Everything is exact (binomial
    weights), no sampling.  The queried set is some fixed k-set; by symmetry its identity is irrelevant."""
    log = Log("grover_dp")
    res = {}
    for N in (64, 256, 1024):
        q, K, m, p1 = grover_poly(N)
        T = m * (K + 1)
        idx = np.arange(N + 1)
        lg1 = np.array([math.lgamma(x + 1) for x in idx])
        logC = np.full((N + 1, N + 1), -np.inf)
        for nn in range(N + 1):
            logC[nn, :nn + 1] = lg1[nn] - lg1[:nn + 1] - lg1[nn - idx[:nn + 1]] - nn * math.log(2)
        P = np.exp(logC)                                   # P[n, w] = C(n,w)/2^n
        assert abs(P[N].sum() - 1) < 1e-12
        d = 2 * T
        recs = []
        for (eps, delta) in ((0.1, 0.1), (0.1, 0.5), (0.2, 0.1), (0.05, 0.5), (0.1, 0.01)):
            v0 = eps * eps * delta / 2
            w0 = C.C_TT * v0 ** 2.5 / d ** 6
            reach = np.zeros((N + 1, N + 1), dtype=bool)
            reach[0, 0] = True
            leaves = []
            min_inf_ratio = np.inf
            n_int = 0
            for k in range(0, N + 1):
                Np = N - k
                pr = P[Np, :Np + 1]
                for b in range(0, k + 1):
                    if not reach[k, b]:
                        continue
                    v = q[b + idx[:Np + 1]]
                    mean = float(pr @ v)
                    var = max(float(pr @ (v * v) - mean * mean), 0.0)
                    if k == N or var <= v0:
                        badw = np.abs(v - mean) > eps
                        leaves.append((k, b, mean, var, float(pr[badw].sum()), int(badw.sum()),
                                       int(np.argmax(badw)) if badw.any() else -1,
                                       int(Np - np.argmax(badw[::-1])) if badw.any() else -1))
                        continue
                    n_int += 1
                    if Np >= 1:
                        d1 = (v[:-1] - v[1:]) ** 2
                        inf = float(P[Np - 1, :Np] @ d1) / 2.0
                        min_inf_ratio = min(min_inf_ratio, inf / w0)
                    reach[k + 1, b] = True
                    reach[k + 1, b + 1] = True
            dens_leaf = np.array([P[k, b] for (k, b, *_r) in leaves])
            frac_bad = np.array([r[4] for r in leaves])
            contrib = dens_leaf * frac_bad
            order = np.argsort(-frac_bad, kind="stable")
            cum_flag = np.cumsum(dens_leaf[order])
            cum_bad = np.cumsum(contrib[order])
            tot = contrib.sum()
            fr = np.r_[0.0, cum_flag]
            fn = np.r_[1.0, (tot - cum_bad) / tot] if tot > 0 else np.r_[1.0, np.zeros(len(cum_bad))]
            worst = sorted([dict(k=int(k), b=int(b), leaf_density=float(P[k, b]), mean=mean, var=var,
                                 frac_bad_in_leaf=fb, bad_density=float(P[k, b] * fb), bad_w_range=[wmin, wmax])
                            for (k, b, mean, var, fb, nb, wmin, wmax) in leaves if fb > 0],
                           key=lambda z: -z["bad_density"])[:8]
            b0 = [r for r in leaves if r[1] == 0]
            rec = dict(N=N, K=K, m=m, T=T, eps=eps, delta=delta, v0=v0, w0=w0, n_reachable_states=int(reach.sum()),
                       n_internal=n_int, n_leaves=len(leaves), n_leaves_with_bad=int((frac_bad > 0).sum()),
                       max_leaf_depth=int(max(r[0] for r in leaves)), min_leaf_depth=int(min(r[0] for r in leaves)),
                       mean_leaf_depth=float((dens_leaf * np.array([r[0] for r in leaves])).sum()),
                       density_bad=float(tot), budget_K_theorem=float((4 * T) ** 8 * eps ** -14 * delta ** -8),
                       min_inf_over_w0=float(min_inf_ratio) if n_int else None,
                       b0_leaf=dict(k=int(b0[0][0]), var=b0[0][3], frac_bad=b0[0][4], bad_density=float(P[b0[0][0], 0] * b0[0][4]),
                                    bad_w_range=[b0[0][6], b0[0][7]]) if b0 else None,
                       worst_leaves=worst,
                       leaf_identity_predictor=dict(flag=fr.tolist(), fn=fn.tolist()),
                       leaf_depth_hist=np.bincount([r[0] for r in leaves], minlength=N + 1)[:max(r[0] for r in leaves) + 1].tolist())
            # FN of the free leaf-identity predictor at a few flag budgets
            rec["leaf_identity_fn"] = {str(r): (float(fn[fr <= r + 1e-15][-1]) if (fr <= r + 1e-15).any() else None)
                                       for r in (2 * tot, 10 * tot, 1e-3, 1e-2, 0.1, 0.5)}
            recs.append(rec)
            log(f"N={N} K={K} m={m} T={T} eps={eps} delta={delta} v0={v0:.3g}: reachable states={rec['n_reachable_states']} internal={n_int} leaves={rec['n_leaves']} "
                f"(with bad {rec['n_leaves_with_bad']}) depth range=[{rec['min_leaf_depth']},{rec['max_leaf_depth']}] mean={rec['mean_leaf_depth']:.1f} "
                f"dens(B)={tot:.5g} (delta={delta}) min Inf/w0={'n/a' if rec['min_inf_over_w0'] is None else '%.3g' % rec['min_inf_over_w0']} K_thm={rec['budget_K_theorem']:.2g}")
            bl = rec['b0_leaf']
            log(f"    b=0 path stops at k={bl['k'] if bl else None} (leaf density {2.0 ** -bl['k'] if bl else float('nan'):.3g}; frac bad in that leaf {bl['frac_bad'] if bl else float('nan'):.4g}); "
                f"leaf-identity predictor FN@flag: {rec['leaf_identity_fn']}")
            log(f"    worst leaves (k,b,leafdens,frac_bad,bad_dens,bad w range): "
                f"{[(w['k'], w['b'], '%.3g' % w['leaf_density'], round(w['frac_bad_in_leaf'], 4), '%.3g' % w['bad_density'], w['bad_w_range']) for w in worst[:5]]}")
        res[str(N)] = dict(N=N, K=K, m=m, T=T, p_by_weight_head=[round(float(q[x]), 5) for x in range(0, 6)] + [round(float(q[x]), 5) for x in (N // 2, N - 1, N)],
                           min_p_w_ge_1=float(q[1:].min()), instances=recs)
        log(f"  q(w) head/tail: {res[str(N)]['p_by_weight_head']}, min_{{w>=1}} q = {q[1:].min():.4f}")
        save("grover_dp", res)
    log("done")


def stage_small():
    """N = 8: exhaustive invariance.  For every bad set: exact XOR-translation stabiliser (all 256 shifts)
    and EXACT permutation stabiliser (all 8! = 40320 coordinate permutations), plus the cheap-statistic
    tests, for Forrelation (n=2) and for Haar-random 1- and 2-query algorithms."""
    log = Log("small")
    rng = np.random.default_rng(4242)
    N = 8
    na = 3
    out = {}
    insts = []
    half = 4
    S_ = C.sgn_table(N)
    pF = C.forrelation_circuit(S_[:, :half], S_[:, half:], int(math.log2(half)))
    insts.append(("forrelation_n2_T2", pF, 2))
    for T in (1, 2):
        for seed in (1, 2, 3):
            q = na + (0 if seed != 2 else 2)
            r = np.random.default_rng(7000 + 10 * T + seed)
            Us = [C.haar_unitary(q, r) for _ in range(T + 1)]
            insts.append((f"random_N8_T{T}_w{q-na}_s{seed}", C.simulate_queries(C.sgn_table(N), Us, q, na), T))
    rows = []
    for (name, p, T) in insts:
        var = float(p.var())
        log(f"== {name}: var={var:.5g} range=[{p.min():.3g},{p.max():.3g}]")
        eps_a = 0.2 if var > 0.06 else 0.15
        combos = [(0.1, 0.1, "max"), (0.1, 0.1, "first")]
        for fr in (0.5, 0.8, 0.95):
            v0 = fr * var
            dl = 2 * v0 / eps_a ** 2
            if dl <= 1.0:
                combos += [(eps_a, dl, "max"), (eps_a, dl, "first")]
        for (eps, delta, rule) in combos:
            out_, t, B = run_instance(p, N, eps, delta, rule, f"{name}_eps{eps:.3g}_d{delta:.3g}_{rule}", rng, d=2 * T,
                                      with_cover=(1, 2, 3), n_random_cover=100)
            a = out_["analysis"]
            row = dict(instance=name, eps=eps, delta=delta, rule=rule, v0_over_var=t["summary"]["v0"] / var, n_bad=out_["n_bad"],
                       density=out_["density"], root_stop=t["summary"]["n_leaves"] == 1, max_depth=t["summary"]["max_depth"],
                       density_err_decision=out_["density_err_decision"])
            if out_["n_bad"] > 0:
                row.update(xor_stab=a["xor_translation_stabilizer_size"], xor_elems=a["xor_stabilizer_elements"],
                           perm_stab_exact=a.get("permutation_stabilizer_size_exact"),
                           ld_ratios=[round(x["ratio"], 3) for x in a["low_degree_fourier"]],
                           ld_max_over_base=[round(x["max_over_baseline"], 2) for x in a["low_degree_fourier"]],
                           mc_mass_pct=a.get("fourier_mass_percentile"), mc_max_pct=a.get("fourier_max_percentile"),
                           random_set_xor_stab=a.get("random_set_xor_stabilizer_sizes"),
                           covers=[(cv["q"], cv["best_flag_rate"], cv["random_baseline_median"]) for cv in a["predictors"]["covers"]],
                           weight_cell_fn=a["predictors"]["hamming_weight_cell"], leafid_fn=a["predictors"]["aa_leaf_identity_free"],
                           bad_weights=a["bad_weight_hist"])
            rows.append(row)
            if out_["n_bad"] > 0:
                log(f"  eps={eps:.3g} d={delta:.3g} {rule:<5} v0/Var={row['v0_over_var']:.2f} rootstop={row['root_stop']} |B|={out_['n_bad']:>4} dens={out_['density']:.4g} "
                    f"XOR-stab={row['xor_stab']} PERM-stab(exact)={row['perm_stab_exact']} LD-mass ratios={row['ld_ratios']} LD-max/base={row['ld_max_over_base']} "
                    f"MC pct mass={row['mc_mass_pct']} covers(q,minflag,randmed)={row['covers']} badw={row['bad_weights']}")
            else:
                log(f"  eps={eps:.3g} d={delta:.3g} {rule:<5} v0/Var={row['v0_over_var']:.2f} rootstop={row['root_stop']} depth={row['max_depth']} |B|=0")
    out["rows"] = rows
    save("small", out)
    log("done")


def stage_relabel():
    """Covariance of the canonical simulator under input relabelings, for Forrelation n=3 (N=16, T=2).
    For a bijection pi of the input coordinates let p_pi = p o pi.  The simulator is covariant iff
    B(p_pi) = pi(B(p)).  Also: exact check that restricting Forrelation's p to any assignment of the
    eight f-coordinates leaves Var unchanged, and the influence vector at the root."""
    log = Log("relabel")
    N = 16
    half = 8
    S_ = C.sgn_table(N)
    p = C.forrelation_circuit(S_[:, :half], S_[:, half:], 3)
    T = 2
    ph = C.walsh(p)
    bt = C.bits(N)
    inf = np.array([((ph ** 2) * (bt[:, i] == 1)).sum() for i in range(N)])
    rep = dict(N=N, var_root=float(p.var()), inf_root=[float(x) for x in inf], total_influence=float(inf.sum()),
               degree=int(bt.sum(1)[np.abs(ph) > 1e-12].max()))
    log(f"root: Var={rep['var_root']:.6g}  influences all equal? {np.allclose(inf, inf[0])}  Inf_i={inf[0]:.6g}  total Inf={inf.sum():.6g}  degree={rep['degree']}")
    # exact variance identity: restrict the 8 f-coordinates (bits 0..7) to any pattern -> Var unchanged
    freeG = list(range(8, 16))
    devs = []
    for pat in range(256):
        fixed = [(i, (pat >> i) & 1) for i in range(8)]
        base = sum(v << i for i, v in fixed)
        sub = p[C.subcube_idx(freeG, base)]
        devs.append(abs(sub.var() - rep["var_root"]))
    rep["max_dev_var_after_fixing_all_f"] = float(max(devs))
    log(f"Var(p restricted to any f-pattern) - Var(p): max abs dev over all 256 patterns = {max(devs):.2e}")
    # same for fixing all g-coordinates
    freeF = list(range(0, 8))
    devs2 = []
    for pat in range(256):
        fixed = [(8 + i, (pat >> i) & 1) for i in range(8)]
        base = sum(v << (i) for i, v in fixed)
        sub = p[C.subcube_idx(freeF, base)]
        devs2.append(abs(sub.var() - rep["var_root"]))
    rep["max_dev_var_after_fixing_all_g"] = float(max(devs2))
    log(f"Var(p restricted to any g-pattern) - Var(p): max abs dev = {max(devs2):.2e}")
    # after fixing all f's, influence of each free g-coordinate = c^2 (Hf)(y)^2 : report max/min over patterns of max_y
    H = C.hadamard_matrix(3).astype(np.float64)
    mx, mn = [], []
    for pat in range(256):
        f = np.array([1 - 2 * ((pat >> i) & 1) for i in range(8)], dtype=np.float64)
        hf = H @ f
        a2 = (hf / 2 ** 5.5) ** 2
        mx.append(a2.max())
        mn.append(a2.max())
    rep["inf_g_max_over_patterns"] = [float(min(mn)), float(max(mx))]
    log(f"after fixing f: max_y Inf_{G_y} ranges over f-patterns in [{min(mn):.4g}, {max(mx):.4g}] (flat spectrum: (N/2)c^2 = {8/2**11:.4g})")
    # covariance tests
    rng = np.random.default_rng(2718)
    eps, delta = 0.35, 0.5
    t0 = C.aa_tree(p, N, eps, delta, rule="max", d=2 * T)
    B0 = np.abs(t0["S"] - p) > eps
    rows = []
    idx = np.arange(1 << N)
    tests = [("swap F<->G blocks", lambda x: ((x & 255) << 8) | (x >> 8)),
             ("cyclic shift +1", lambda x: ((x << 1) & 0xFFFF) | (x >> 15)),
             ("swap bits 0,1", lambda x: x ^ (((x >> 0) ^ (x >> 1)) & 1) ^ ((((x >> 0) ^ (x >> 1)) & 1) << 1)),
             ("random permutation", None), ("random permutation", None), ("random permutation", None)]
    for (nm, pi) in tests:
        if pi is None:
            perm = rng.permutation(N)
            def pi(x, perm=perm):
                return sum(((x >> i) & 1) << int(perm[i]) for i in range(N))
        img = pi(idx)
        p_pi = p[img]                       # p_pi(x) = p(pi(x))
        t1 = C.aa_tree(p_pi, N, eps, delta, rule="max", d=2 * T)
        B1 = np.abs(t1["S"] - p_pi) > eps   # bad set of the relabelled instance, in relabelled coordinates
        B0_img = np.zeros(1 << N, dtype=bool)
        B0_img[idx] = B0[img]               # {y : pi(y) in B0}
        row = dict(name=nm, n_bad_original=int(B0.sum()), n_bad_relabeled=int(B1.sum()), n_bad_pi_of_B=int(B0_img.sum()),
                   n_symmetric_difference=int((B1 ^ B0_img).sum()), covariant=bool(np.array_equal(B1, B0_img)),
                   n_leaves_original=t0["summary"]["n_leaves"], n_leaves_relabeled=t1["summary"]["n_leaves"],
                   first_queries_original=[nd["chosen"] for nd in t0["nodes"] if nd["chosen"] is not None][:3],
                   first_queries_relabeled=[nd["chosen"] for nd in t1["nodes"] if nd["chosen"] is not None][:3])
        rows.append(row)
        log(f"  {nm:<20} |B|={row['n_bad_original']} |B(pi)|={row['n_bad_relabeled']} |pi(B)|={row['n_bad_pi_of_B']} sym.diff={row['n_symmetric_difference']} "
            f"covariant={row['covariant']} leaves {row['n_leaves_original']} vs {row['n_leaves_relabeled']} first queries {row['first_queries_original']} vs {row['first_queries_relabeled']}")
    # translation relabeling x -> x xor r: for the phase oracle this is a symmetry only for r = all-ones; test a few r
    trows = []
    for r in (1, 3, 255, 256, 0xAA, 0x8001):
        img = idx ^ r
        p_r = p[img]
        t1 = C.aa_tree(p_r, N, eps, delta, rule="max", d=2 * T)
        B1 = np.abs(t1["S"] - p_r) > eps
        B0_img = np.zeros(1 << N, dtype=bool)
        B0_img[idx] = B0[img]
        trows.append(dict(r=int(r), n_bad_relabeled=int(B1.sum()), n_bad_xor_of_B=int(B0_img.sum()), covariant=bool(np.array_equal(B1, B0_img)),
                          n_symmetric_difference=int((B1 ^ B0_img).sum())))
        log(f"  x->x xor {int(r):<6}            |B|={trows[-1]['n_bad_relabeled']} |B xor r|={trows[-1]['n_bad_xor_of_B']} sym.diff={trows[-1]['n_symmetric_difference']} covariant={trows[-1]['covariant']}")
    rep["permutation_tests"] = rows
    rep["translation_tests"] = trows
    save("relabel", rep)
    log("done")


# ==============================================================================================
if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("stage")
    a = ap.parse_args()
    dict(validate=stage_validate, forrelation=stage_forrelation, random=stage_random, grover16=stage_grover16,
         rfs=stage_rfs, forrelation_sampling=stage_forrelation_sampling, grover_dp=stage_grover_dp, small=stage_small, relabel=stage_relabel)[a.stage]()
