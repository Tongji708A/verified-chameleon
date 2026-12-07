# Verified Chameleon Hybrid 2PC & Seeded Offline Dealer in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-chameleon/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-chameleon/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Chameleon: A Hybrid Secure Computation Framework for Machine Learning Applications* by M. Sadegh Riazi, Christian Weinert, Oleksandr Tkachenko, Ebrahim M. Songhori, Thomas Schneider, and Farinaz Koushanfar (ACM ASIACCS 2018, pp. 707–721), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Chameleon** (24 machine-checked declarations across 4 modules, kernel trust level 0):

- **Single-Seed STP Offline Bandwidth Compression (`SeededSTPBeaverDealer.lean`)**: Proves that generating `(a_0, b_0, c_0)` from a shared PRG seed between `STP` and `P_0` requires transmitting only `(a_1, b_1, c_1)` to `P_1` (`3` ring elements instead of `6`, a **`2×`** dealer bandwidth cut and **`100+×`** cut vs. 2PC OT-based triple generation!).
- **Exact Online Beaver Multiplication (`OnlineBeaverRingMultiply.lean`)**: Proves algebraic exactness `(e := x - a, d := y - b)` reconstructing `x * y` from additive shares without revealing `x` or `y`.
- **Hybrid `A ↔ Y ↔ B` Layer Composition (`HybridABYShareSwitch.lean`)**: Proves invariant preservation across mixed arithmetic matrix multiplication and boolean/garbled activation gates.
- **Colluding-STP & Triple-Reuse Counterexamples (`ChameleonSoundnessExtractor.lean`)**: Proves that (a) if `STP` colludes with `P_0`, knowing `a = a_0 + a_1` unmasks `x = e + a` immediately, and (b) reusing one Beaver triple `(a, b, c)` across two multiplications `x` and `x'` leaks `x - x' = e - e'`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Chameleon's Semi-Honest Third Party (`STP`) single-seed PRG share generation cutting offline dealer-to-P0 bandwidth to a single 128-bit seed while sending only `c_1 = a·b - c_0` to P1! | `seeded_beaver_triple_invariant`, `chameleon_strictly_halves_asymptotic_dealer_traffic`, `concrete_million_64bit_triples_bandwidth_saving`, `p0_share_alone_independent_of_p1_triple_share`, `p1_c1_masked_by_p0_prg_c0`, `chameleonDealerBits_uses_prg_seed`, `p0_expansion_costs_zero_dealer_bits` | [`SeededSTPBeaverDealer.lean`](VerifiedChameleon/SeededSTPBeaverDealer.lean) |
| Online 2PC Beaver-triple multiplication over `ℤ` / `ZMod 2^ℓ` (`(x_0+x_1)(y_0+y_1) = c_0 + c_1 + e·b + d·a + e·d`) with masked differences `(e, d)` | `beaver_online_shares_sum_to_exact_product`, `opened_mask_e_equals_x_minus_a`, `opened_mask_e_perfectly_hides_x`, `bilinear_dot_product_2_dim`, `public_constant_scale_free_local_op`, `z0_z1_sum_eq_product` | [`OnlineBeaverRingMultiply.lean`](VerifiedChameleon/OnlineBeaverRingMultiply.lean) |
| Arithmetic-to-Yao/Boolean share conversion `x = (x_0 + x_1)` feeding linear dot products into non-linear sign/ReLU activations | `a2y2a_relu_reconstructs_exact_activation`, `relu_nonnegative`, `relu_idempotent`, `p1_output_share_hides_activation`, `fixed_point_scale_positive_preserved_by_relu` | [`HybridABYShareSwitch.lean`](VerifiedChameleon/HybridABYShareSwitch.lean) |
| STP-party collusion breakdown (`STP + P0` recovers `P1`'s private input from `e = x - a`!) and reused-Beaver-triple difference leakage | `stp_colluding_with_p0_recovers_p1_private_input`, `reusing_same_beaver_triple_across_two_inputs_leaks_difference`, `isolated_stp_without_online_transcript_learns_zero`, `corrupted_stp_bad_c1_shifts_product_by_exact_error`, `bad_c1_differs_from_honest_complement_by_err`, `reused_beaver_mask_leaks_second_factor_difference` | [`ChameleonSoundnessExtractor.lean`](VerifiedChameleon/ChameleonSoundnessExtractor.lean) |

Total machine-checked declarations audited: **24** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Non-Collusion Boundary of the Semi-Honest Third Party (`STP`) ([`ChameleonSoundnessExtractor.lean`](VerifiedChameleon/ChameleonSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Unlike pure 2PC where offline triples are generated via oblivious transfer, Chameleon's `STP` knows both `a_0` and `a_1` (`a = a_0 + a_1`) during offline generation!
   - **Our Solution**: We prove both perfect additive masking against an isolated `P_0`, `P_1`, or `STP` (since `STP` sees zero online traffic `(e, d)`) AND an explicit extraction theorem showing `STP + P_0` collusion recovers `x = e + a_0 + a_1`.
2. **Catastrophic Linear-Relation Leakage Under Beaver Triple Reuse ([`ChameleonSoundnessExtractor.lean`](VerifiedChameleon/ChameleonSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Re-using correlated randomness `(a, b, c)` across two neurons publishes `e_1 = x_1 - a` and `e_2 = x_2 - a`.
   - **Our Solution**: We prove `(x_1 - a) - (x_2 - a) = x_1 - x_2` and enforce injective per-gate PRG nonce indexing.

## Scope

This repository mechanizes PRG-seeded STP Beaver-triple generation, online ring multiplication, hybrid `A/B/Y` share conversion, and STP-collusion / triple-reuse counterexamples of Chameleon.

## Axiom Audit

[`VerifiedChameleon/Audit/Axioms.lean`](VerifiedChameleon/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedChameleon/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_chameleon,
  author       = {Xu, Hao},
  title        = {{Verified Chameleon}: A {Lean~4} Formalization of PRG-Seeded Semi-Honest Third-Party Beaver Triples, Arithmetic-Boolean-Yao Hybrid Layer Switching, Fixed-Point Linear Dot Products, and Colluding-Dealer Key Recovery Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-chameleon}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Chameleon: A Hybrid Secure Computation Framework for Machine Learning Applications* by M. Sadegh Riazi, Christian Weinert, Oleksandr Tkachenko, Ebrahim M. Songhori, Thomas Schneider, and Farinaz Koushanfar (ACM ASIACCS 2018, pp. 707–721). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
