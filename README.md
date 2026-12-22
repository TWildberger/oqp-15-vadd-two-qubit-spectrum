# Open Quantum Problem #15 (Two-Qubit Resolution): Separability from Spectrum & Verstraete–Audenaert–De Moor Theorem (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the two-qubit resolution of **Open Quantum Problem 15** (*Separability from spectrum*, [oqp.iqoqi.oeaw.ac.at/separability-from-spectrum](https://oqp.iqoqi.oeaw.ac.at/separability-from-spectrum)) and the exact spectral characterization of **Verstraete, Audenaert, De Bie, and De Moor (2001, Theorem 1)**, aligned verbatim with [`FormalConjectures/OpenQuantumProblems/15.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/OpenQuantumProblems/15.lean).

## Verified Public Theorems (`comparator.json`)

All six bipartite definitions (`IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, `IsAbsolutelyPPT`) in `Challenge.lean` and `Solution.lean` are copied verbatim from `FormalConjectures/OpenQuantumProblems/15.lean` at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`. `comparator.json` directly verifies the following **five** public theorems in `Solution.lean` against `Challenge.lean`:

1. **`OpenQuantumProblem15.isSeparable_iff_isPPT_two_qubit`** *(Woronowicz 1976 / Peres–Horodecki 1996)*: For every two-qubit density matrix $\rho \in M_{\text{Fin } 2 \times \text{Fin } 2}(\mathbb{C})$, `IsSeparable ρ ↔ IsPPT ρ`.
2. **`OpenQuantumProblem15.separability_from_spectrum.variants.two_qubit`** *(Positive Two-Qubit Resolution of OQP #15)*: For every two-qubit density matrix $\rho$, `IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ`.
3. **`OpenQuantumProblem15.isAbsolutelySeparable_iff_isAbsolutelyPPT_two_qubit`**: For every two-qubit density matrix $\rho$, `IsAbsolutelySeparable ρ ↔ IsAbsolutelyPPT ρ`.
4. **`OpenQuantumProblem15.separability_from_spectrum.variants.vadd_spectral_necessity`** *(Verstraete–Audenaert–De Bie–De Moor 2001, Theorem 1, necessity)*: Every absolutely PPT two-qubit operator with ordered nonnegative spectrum $\mu_1 \ge \mu_2 \ge \mu_3 \ge \mu_4 \ge 0$ satisfies $\mu_1 \le \mu_3 + 2\sqrt{\mu_2 \mu_4}$.
5. **`OpenQuantumProblem15.separability_from_spectrum.variants.verstraete_audenaert_de_moor`** *(Verstraete–Audenaert–De Bie–De Moor 2001, Theorem 1, complete spectral criterion)*: For every two-qubit density matrix $\rho$ with ordered spectrum $\mu_1 \ge \mu_2 \ge \mu_3 \ge \mu_4 \ge 0$ ($\sum_i \mu_i = 1$),
   $$\operatorname{IsAbsolutelySeparable}(\rho) \iff \mu_1 \le \mu_3 + 2\sqrt{\mu_2 \mu_4}.$$

*(Scope note: the unrestricted arbitrary-dimension conjecture `OpenQuantumProblem15.separability_from_spectrum` for general $(N, M)$ remains open in quantum information theory and is not claimed here.)*

## Supporting Theorems (`OQP15Proofs.lean` and `OQP38PeresHorodecki.lean`)

To prove the five `comparator.json` targets in `Solution.lean` without external dependencies beyond stock `Mathlib`, two internal proof modules establish the underlying convex-cone and spectral-rearrangement machinery (checked by Lean and `leanchecker --fresh Solution` as transitive dependencies of `Solution.lean`, though not listed directly in `comparator.json`):

- **`OQP38PeresHorodecki.inSepCone_of_isPPT2`** (`OQP38PeresHorodecki.lean`): Proves via quadratic product-kernel solving, singlet swap-conjugation symmetry, and dual-range rank-1 product subtraction that every positive semidefinite $4 \times 4$ complex matrix with positive partial transpose decomposes as a finite sum $\sum_i X_i \otimes Y_i$ of tensor products of positive semidefinite $2 \times 2$ matrices.
- **`OQP15Proofs.vadd_spectral_sufficiency_appt` & `OQP15Proofs.rearrangement_four_doubly_stochastic`** (`OQP15Proofs.lean`): Establishes two-qubit pure-state Schmidt decomposition, partial-transpose Rayleigh-quotient spectral pairing, Birkhoff/Abel rearrangement over $4 \times 4$ unitary doubly-stochastic matrices, and magic-Bell unitary witness construction.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
# Linux 6-kernel bubblewrap audit:
lake comparator --paranoid --config comparator.json
```

Local `Challenge.lean` vs. `Solution.lean` declaration-skeleton parity and standard axiom footprint (`[propext, Classical.choice, Quot.sound]`) are checked at compile time by `Audit.lean`.
