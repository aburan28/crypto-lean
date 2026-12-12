# Algebra maps fix base-field points (Frobenius on `E(F_q)`)

Source `1a37a1ab6c` (module SHA-256 `d428ac7c9c666538…`) passes build001 and the canonical repository-wide source/axiom gate: `PASS`, 1674 theorems, 0 failures, 248 trusted (the existing `native_decide` certificates listed in `tools/lean/trusted-native.txt`; none in this module). The four new declarations use only `propext`, `Classical.choice` and `Quot.sound`. Source hashes, the build and the full gate logs are in [`receipts/base-field-points-20261129/`](receipts/base-field-points-20261129/). Hosted CI is separate.

## Target and consumer

`CryptoLean.Curve.BaseFieldPoints`. For a Weierstrass curve `W` over a field `K`, every
`K`-algebra map `f : L →ₐ[K] L'` fixes the image of the `K`-rational points:
`map f ∘ map (ofId K L) = map (ofId K L')`. Over a finite field this says that the `q`-power
Frobenius induces the identity on `E(F_q)`, and also fixes the image of `E(F_q)` in `E(L)`.

**Consumer.** isogeny-labs/workspace, `docs/notes/p192-protocol-rerun-20261125/lean` (`P192CM`).
There the finite-field case was first proved study-locally as `P192CM.map_frobeniusAlgHom_eq_id`
and listed as an upstream candidate. It is used for the step "`u + v·π` acts on `E(F_p)` as
`u + v`" of the P-192 scalar-action argument.

**Second fit, not changed here.** `CryptoLean.Secp256k1.M16FrobeniusPointSplit.frobeniusPoint` is
`Point.map` along a Frobenius `K`-algebra map. `frobeniusAlgHom_map_ofId` would give its action on
`F_p`-rational points directly.

**Reference.** Silverman, *The Arithmetic of Elliptic Curves*:
- §III.1 and §III.4: the Galois action on `E(K̄)` has `E(K)` as its fixed set;
- §V.1: the `q`-power Frobenius over `F_q`.

## lean-instance-gate fields

1. **Structure above.** Mathlib's `WeierstrassCurve.Affine.Point` with its `AddCommGroup` instance,
   and `Point.map (f : F →ₐ[S] K) : (W'⁄F).Point →+ (W'⁄K).Point`.
2. **Theorems used as stated.** These are `Point.map_map`, `Point.map_id`, `AlgHom.subsingleton_id`
   (`Subsingleton (R →ₐ[R] A)`) and `FiniteField.frobeniusAlgHom`, all at the pinned Mathlib
   `cfc55fc`.
3. **Object as an instance.** The Frobenius on points is `Point.map` along
   `FiniteField.frobeniusAlgHom K L`, which acts coordinatewise by `x ↦ x^q`
   (`Point.map_some`, `coe_frobeniusAlgHom`).
4. **Assembly probe.** The four statements were compiled against the pinned Mathlib at the
   concrete argument shapes (`R = S = K`, `F = L`). All instance arguments resolve; no new
   instance is needed.
5. **Missing components.** None. Each proof is a rewrite by the laws in field 2, or an application
   of an earlier theorem in this module.
6. **Inheritance.**

| operation | how it is obtained |
|:--|:--|
| `+` on points | Mathlib's `AddCommGroup` instance |
| Frobenius on points | `Point.map (FiniteField.frobeniusAlgHom K L)` |
| composition of point maps | `Point.map_map` |
| uniqueness of `K`-algebra maps out of `K` | `AlgHom.subsingleton_id` |
| identity of `Point.map (ofId K K)` | `Point.map_id` |

## Statements

| declaration | kind | hypotheses |
|:--|:--|:--|
| `map_map_ofId` | law (generic) | `K`, `L`, `L'` fields with `DecidableEq`; `f : L →ₐ[K] L'` |
| `map_eq_id` | law | `f : K →ₐ[K] K` |
| `map_frobeniusAlgHom_eq_id` | law, finite field | `[Fintype K]` |
| `frobeniusAlgHom_map_ofId` | law, finite field | `[Fintype K]`, `L` a field and a `K`-algebra |

`DecidableEq` is Mathlib's own requirement for the point-group law. It is not an added
assumption.

## Fidelity (formal vs claim)

| claim | Lean | weaker or different |
|:--|:--|:--|
| "the Galois action fixes `E(K)`" | `map_map_ofId` | Stated for any `K`-algebra map between fields, not only automorphisms of `K̄`. That is more general. Nothing is said about points not in the image of `E(K)`. |
| "the `q`-power Frobenius is the identity on `E(F_q)`" | `map_frobeniusAlgHom_eq_id` | none |
| "Frobenius fixes `E(F_q) ⊂ E(L)`" | `frobeniusAlgHom_map_ofId` | none |

## Builds and receipts

- **Build001.** `lake env lean CryptoLean/Curve/BaseFieldPoints.lean` at Lean `v4.35.0` /
  Mathlib `cfc55fc` exited 0 with no errors or warnings, on the first attempt. No statement was
  changed, no proof limit was raised, and there is no `native_decide`, no custom axiom and no
  numerical case.
- **Canonical proof gate.** `tools/proof-gate.sh` was run on the repository-wide target (`.`),
  with the module staged at exactly the content of source commit `1a37a1ab6c`. Result: `PASS`, 1674
  theorems, 0 failing, 248 trusted (pre-existing); exit 0.
- **Hosted CI** is separate.
