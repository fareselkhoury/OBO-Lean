# Lean 4 formalization of generalization in bilevel least squares with overparameterized neural networks (NeurIPS 2026)

El Khoury, Pauwels, Vaiter, Arbel. *On Generalization in Bilevel Least Squares with Overparameterized Neural Networks*. NeurIPS 2026.

Paper: [arXiv:2611.10803](https://arxiv.org/abs/2611.10803)

This repository contains a Lean 4 / Mathlib formalization of the paper. Every proof given in the
paper is **machine-checked**: there is no `sorry` and no added `axiom`, and the 118 main theorems
listed in `Audit.lean` depend only on Lean's three standard axioms. Results that the paper imports
from other works are stated as explicit, named hypotheses.

## Main results

| Paper | Lean | File |
|---|---|---|
| Theorem 2.4 (projected mini-batch SGD) | `theorem_2_4`, `theorem_2_4_algorithm` (Algorithm 1, end to end) | `SGD.lean`, `Algorithm.lean` |
| Theorem C.5, Corollary C.6 | `theorem_C5`, `corollary_C6` | `SGD.lean` |
| Proposition 2.1 (hypergradient and smoothness) | `BilevelLS.hasFDerivAt_Fval`, `BilevelLS.prop_2_1` | `Hypergradient.lean` |
| Lemma F.3, Proposition F.4 | `BilevelLS.lemma_F3_h`, `BilevelLS.lemma_F3_a`, `BilevelLS.prop_F4` | `Hypergradient.lean` |
| Lemmas C.1–C.3 (plug-in estimator) | `BilevelLS.lemma_C1`, `BilevelLS.lemma_C2`, `BilevelLS.lemma_C3` | `Estimator.lean` |
| Proposition 3.1, Corollary 3.2 | `prop_D4_final`, `prop_D5`, `corollary_3_2_rates` | `EndToEnd.lean`, `GeneralizationNTK.lean` |
| Lemmas D.1–D.3, Proposition D.6 | `lemma_D1`, `lemma_D2`, `lemma_D3`, `prop_D6` | `NTK.lean`, `NTKLipschitz.lean`, `Rates.lean` |
| Proposition D.4 | `prop_D4`, `prop_D4_final` | `EndToEnd.lean` |
| Lemmas E.1, E.2 | `lemma_E1`, `lemma_E2` | `Network.lean` |
| Lemma E.4 | `lemma_E4` | `AppendixG.lean` |
| Lemmas E.7–E.9, Corollary E.10 | `lemma_E7`, `lemma_E8_full`, `lemma_E9`, `corollary_E10`, `corollary_E10_prob` | `EigenLower.lean`, `EndToEnd.lean` |
| Lemmas E.13, E.15 | `lemma_E13_NTK`, `lemma_E13_NN`, `lemma_E15` | `NTK.lean`, `NNvsNTK.lean` |
| Lemmas E.16, E.19 | `lemma_E16`, `lemma_E19_final` | `GaussianTail.lean`, `NNvsNTK.lean` |
| Lemma E.21 | `lemma_E21` | `SpectralRates.lean` |
| Propositions E.22, E.25 | `prop_E22_bound`, `prop_E25` | `GeneralizationNTK.lean`, `EndToEnd.lean` |
| Corollary G.5, Lemmas G.6, G.7 | `cor_G5`, `lemma_G6_norm`, `lemma_G7_right_inv`, `analytic_xhat`, `analytic_phiInv` | `SobolevAssembly.lean`, `AppendixG.lean`, `Analytic.lean` |
| Equation (69), Corollary G.8 | `eq_69`, `cor_G8` | `KernelG8.lean` |
| Corollary G.9, Lemmas G.10, G.11 | `cor_G9_sub`, `cor_G9_sup`, `cor_G9_proper`, `lemma_G10`, `lemma_G11_sub`, `lemma_G11_sup` | `SphereSpectral.lean` |
| Theorem G.12, Corollary G.13 | `theorem_G12_step1`, `theorem_G12_step3`, `cor_G13` | `LipschitzSphere.lean`, `SobolevAssembly.lean` |
| Appendix H | `rkhs_L2_bound`, `nonzero_eigen_transfer`, `interp_embed` | `SobolevAssembly.lean` |
| Lemmas I.1–I.10, Remark C.7 | `lemma_I1_min`, `lemma_I2`, `lemma_I3`, `lemma_I4`, `lemma_I5`, `lemma_I6_2`, `lemma_I7`, `lemma_I8`, `lemma_I9`, `lemma_I10_ii`, `remark_C7` | `Auxiliary.lean`, `Auxiliary2.lean`, `CapMeasure.lean`, `NTK.lean` |

## Setting

* Functions in $L^2(\mathcal X)$ are $\sigma(X)$-measurable functions on the sample space, so that
  $h^\star_\omega = \mathbb E[g_\omega(z) \mid x]$ and $b^\star = \mathbb E[y \mid x]$ are conditional
  expectations (`BilevelLS`, `Hypergradient.lean`).
* Algorithm 1 is a probability space with fresh i.i.d. mini-batches independent of the past
  (`Algorithm1`, `Algorithm.lean`). It adds three technical side conditions that the paper leaves
  implicit: uniformly bounded estimators, joint measurability, and a measurable envelope for the
  supremum over $\Omega$.
* Vectors in $\mathbb R^k$ have type `Fin k → ℝ`; Euclidean quantities use `vnorm` and `nsq`. RKHSs
  are given by feature maps. The matrix exponential is defined by spectral calculus (`expNeg`).
* Appendix G.2 works with spherical-harmonic components: a function on $S^p$ is a family
  $(f_k)_k$ with $f_k \in Y_k$ (`SphereSpectral.lean`).
* The end-to-end statements (`prop_E25`, `prop_D4`, `corollary_E10_prob`) are about abstract
  random predictors and events. The concrete random experiment (data sampling, Gaussian
  initialization, gradient flow of the finite network) is not constructed.
* `Sanity.lean` gives concrete instances satisfying all hypotheses of `lemma_E21`, Corollary G.9,
  `prop_E25` and `prop_D4`, so these results are not vacuous.

## Checking the proofs

Requires [Lean](https://lean-lang.org) (installed through `elan`). From the project folder:

```
lake exe cache get          # download the compiled Mathlib
lake build                  # check all proofs
lake env lean Audit.lean    # list the axioms used by each main theorem
```

The build succeeds with no errors and no warnings, and every line printed by the audit ends with
`[propext, Classical.choice, Quot.sound]`.

## Project structure

* `BilevelNTK/`: the formalization (25 Lean files, about 8,400 lines).
* `BilevelNTK.lean`: imports every file in `BilevelNTK/`.
* `Audit.lean`: axiom check of the main theorems.
* `lakefile.toml`, `lean-toolchain`: build configuration (Lean and Mathlib v4.24.0).
* `.github/workflows/build.yml`: continuous integration (build, axioms, no `sorry`).
