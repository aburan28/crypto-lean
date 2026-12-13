#!/usr/bin/env python3
"""Print the structure analyses stored in a results JSON.  Usage: python3 show.py <json> [key ...]"""
import json, sys
R = json.load(open(sys.argv[1]))
keys = sys.argv[2:]


def show(x):
    s = x["analysis"]
    print("---", x["instance"], "rule=%s eps=%s delta=%s" % (x["rule"], x["tree"]["eps"], x["tree"]["delta"]),
          "|B|=%d" % x["n_bad"], "dens=%.4g" % x["density"], "maxdepth=%s" % x["tree"]["max_depth"],
          "leaves with bad=%s/%s" % (s["n_leaves_with_bad"], s["n_leaves"]), "err_dec=%.4g" % x["density_err_decision"])
    if x["n_bad"] == 0:
        return
    print("  xor-translation stabilizer size", s["xor_translation_stabilizer_size"], "elements", s["xor_stabilizer_elements"][:8],
          "| max autocorr(r!=0)/|B| = %.3f" % s["xor_autocorr_max_nonzero_shift_over_nb"])
    print("  permutation: signature class sizes", s["signature_class_sizes"], "trivial stabilizer(proven)=", s["signature_trivial_stabilizer"],
          "| exact stab (N<=8):", s.get("permutation_stabilizer_size_exact"), "| transpositions preserving B:", s.get("transpositions_preserving_B"),
          "| random perms preserving: %s/%s" % (s.get("random_permutations_preserving_B"), s.get("random_permutations_tested")))
    print("  low-degree Fourier of 1_B: mass ratio vs random baseline per degree", [round(d["ratio"], 2) for d in s["low_degree_fourier"]],
          "max-coef/baseline", [round(d["max_over_baseline"], 2) for d in s["low_degree_fourier"]])
    print("  Monte-Carlo percentile of observed mass among 200 random sets:", s.get("fourier_mass_percentile"), " of max coef:", s.get("fourier_max_percentile"))
    p = s["predictors"]
    dens = x["density"]
    print("  FN rate of predictors (flag-rate budget -> FN):")
    for nm in ("hamming_weight_cell", "aa_leaf_identity_free", "aa_leaf_variance_high_first", "aa_leaf_variance_low_first"):
        print("    %-28s" % nm, {k.split("<=")[1][:6]: (round(v, 3) if v is not None else None) for k, v in p[nm].items()})
    print("    best single bit:", p["best_single_bit"])
    for c in p["covers"]:
        import numpy as np
        import e3core as C
        fr = np.array(c["frontier"]["flag"]); fn = np.array(c["frontier"]["fn"])
        fns = [C.fn_at(fr, fn, r) for r in (2 * dens, 10 * dens, 0.1, 0.5)]
        print("    q=%d-query cover: min flag rate with zero FN = %.4g (coords %s); random-set baseline median %s (n=%d); FN at flag<=2dens,10dens,0.1,0.5: %s" % (
            c["q"], c["best_flag_rate"], c["best_coords"], ("%.4g" % c["random_baseline_median"]) if c["random_baseline_median"] is not None else None,
            len(c["random_baseline_min_flag"]), [round(v, 3) if v is not None else None for v in fns]))
    print("  worst leaves (depth,size,bad,frac_bad,var):", [(d["depth"], d["size"], d["bad"], round(d["frac_bad"], 3), "%.2g" % d["var"]) for d in s["bad_per_leaf"][:6]])
    print("  bad-input Hamming-weight histogram:", s["bad_weight_hist"])
    print("  leaf depth histogram:", s["leaf_depth_hist"])


def walk(o):
    if isinstance(o, dict):
        if "analysis" in o and "predictors" in o["analysis"]:
            show(o)
        else:
            for v in o.values():
                walk(v)
    elif isinstance(o, list):
        for v in o:
            walk(v)


if keys:
    for k in keys:
        walk(R[k])
else:
    walk(R)
