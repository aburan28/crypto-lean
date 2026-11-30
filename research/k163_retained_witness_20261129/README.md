# K-163 retained-witness certificate

Date: 2026-11-29

This record freezes the first self-contained Lean certificate recovered from the
K-163 degree-45,641 isogeny experiment. It establishes the binary field tower
and reconstructs the retained witness x-coordinate. It also checks that the
concrete base-field endpoint coordinates recovered by the native certificate
satisfy their binary curve equation. It does **not** establish an isogeny, a
dual map, an ECDLP speedup, or a weak-curve result.

## Reproducibility boundary

- Repository base: `fab2386e800b24f183b4b682bf81b10607be3f21`
- Lean: `v4.35.0`
- Mathlib: `cfc55fc58714a59dc06e6e79edc6d1d95140d3c2`
- Retained GP verifier source hash from the archived run:
  `70cf599c0c870e0d3d06a704eead2a1aabba3b7e37f43d8c313f203d2b783009`

The archived source-to-transcript comparison matched all 20 coefficients. A
fresh read of the encrypted producer repository was deliberately not attempted
in this environment because the user deferred the KEY-dependent lane. The Lean
file fixes the recovered coefficient transcript exactly; it does not claim a
fresh producer execution.

## Kernel-checked claims

`CryptoLean/Curve/K163BinaryTower.lean` proves:

1. The NIST sect163k1 modulus
   `X^163 + X^7 + X^6 + X^3 + 1` is irreducible over `GF(2)`.
2. The retained degree-20 modulus
   `X^20 + X^17 + X^16 + X^12 + X^9 + X^6 + X^5 + X^4 + X^3 + X^2 + 1`
   is irreducible over `GF(2)`.
3. That degree-20 polynomial stays irreducible over the degree-163 base field.
4. The resulting tower has relative degrees 163 and 20, total degree 3260,
   and cardinality `2^3260`.
5. A generic Horner carryless multiplier `natMulMod` agrees with
   multiplication modulo a binary field polynomial.

`CryptoLean/Curve/K163RetainedWitness.lean` fixes all 20 recovered base-field
coefficients, decodes them into the certified tower, and proves that the
resulting tower element `retainedX` is nonzero. It also proves that natural
bitmask XOR, squaring, and multiplication agree with arithmetic in the
concrete K-163 base field.

`CryptoLean/Curve/K163EndpointCertificate.lean` fixes the recovered endpoint
coordinates

- `x = 0457fab51168db11117dc1614ced7e56c07ba0d957`,
- `y = 07af3d03e5a17674b26b18daf51dbdc3094301257b`, and
- `a6 = 07b575404640ce600978ba371e5885cb908ded72c4`,

kernel-checks their closed 163-bit mask equality, and proves
`y² + xy = x³ + x² + a6` in the certified base field. This proves only
on-curve membership for the supplied endpoint model; it does not prove that
the point is the image of the NIST generator, has the NIST subgroup order, or
has cheaper discrete-log arithmetic.

`CryptoLean/Curve/K163ConductorGap.lean` proves the exact arithmetic boundary
for the degree-45,641 lane: the NIST subgroup order is congruent to 28,386
modulo 45,641, hence the two are coprime. It then specializes the existing
generic dual-map theorem to prove that a degree-45,641 map with dual preserves
the generator order and transfers every image discrete logarithm unchanged
back to the original K-163 subgroup. Thus the large conductor gap alone cannot
remove or shrink the target DLP; endpoint arithmetic cost remains a separate
measurement question.

The axiom audit reports only Lean/Mathlib's standard logical axioms (`propext`,
`Classical.choice`, and `Quot.sound`, as applicable). The four source files
contain no `sorry`, `admit`, custom `axiom`, or `unsafe` declaration.

## Commands

With the repository's pinned toolchain available:

```text
lake build CryptoLean.Curve.K163BinaryTower
lake build CryptoLean.Curve.K163ConductorGap
lake build CryptoLean.Curve.K163RetainedWitness
lake build CryptoLean.Curve.K163EndpointCertificate
lake env lean research/k163_retained_witness_20261129/K163RetainedWitnessAxiomAudit.lean
lake build CryptoLean
```

The original retained-witness integration build completed successfully after
the K-163 specialization: 9,194 jobs. The endpoint extension was checked by
compiling each changed module directly and by running the combined axiom audit.
An umbrella import attempt in this constrained workspace stopped on an
unrelated missing Mathlib cache object; repository CI remains the integration
gate for this extension.

## Artifact hashes

```text
6c1aa36ba4eb8d7fb35ee816084fcf4d45abe31727ec6bc7f79ce8aac6dff35b  CryptoLean/Curve/K163BinaryTower.lean
b02fb59877687e6963175fa1081d9f3e967bf06148153e956fefef380c62d4df  CryptoLean/Curve/K163ConductorGap.lean
55c98fe6f6b04374a0bd68245bcf971cfa50a40581f11e95ab6e278c5b80fef1  CryptoLean/Curve/K163RetainedWitness.lean
d9411104c846dba34639782373e7749cd48dfe45a6cf6cb1026b738ae6f6aa7e  CryptoLean/Curve/K163EndpointCertificate.lean
45575e460868826a58fe87783e628ef31c6826333d13a199caecbd82fd92f69f  .lake/build/lib/lean/CryptoLean/Curve/K163BinaryTower.olean
80eb52681420f8842bcc67aa50ec92c2356f760e44cc319e8d536debf26602fd  .lake/build/lib/lean/CryptoLean/Curve/K163ConductorGap.olean
d603e657bacf46898c3c5044535cccc1dcbf140a728553ba5fe345fc6e73f2d7  .lake/build/lib/lean/CryptoLean/Curve/K163RetainedWitness.olean
ca414ca6cb951bda552105636d1607c4a57734158431b4feae6c9681f7fd245d  .lake/build/lib/lean/CryptoLean/Curve/K163EndpointCertificate.olean
```

## Remaining proof obligations

Before this can support any weakness claim, the following must be certified:

1. Bind the certified endpoint point to the explicit degree-45,641 forward map
   and the NIST generator image.
2. Prove the endpoint point has the exact NIST subgroup order.
3. Bind `retainedX` to a selected kernel point, including a valid
   Artin--Schreier y-coordinate, and prove it has exact order 45,641.
4. Reproduce and certify the retained ladder representatives at 19,683 and
   25,959.
5. Prove the Koblitz relation `tau^2 - tau + [2] = 0` on the selected point.
6. Construct the degree-45,641 forward map, its dual, kernels, and both
   compositions.
7. Measure end-to-end transfer and ECDLP costs against matched native controls.

The large conductor gap remains useful for studying endpoint formulas and
evaluation cost, but the Lean specialization now proves that its coprime dual
pair preserves the NIST subgroup DLP exactly. The next proof target for the
retained witness is selected-point binding and exact order; the KEY-dependent
producer should remain gated until the independent degree-73 control succeeds.
