/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Open Quantum Problem 15: Two-Qubit Separability from Spectrum & Verstraete–Audenaert–De Moor Theorem (`Challenge.lean`)

Matches `FormalConjectures/OpenQuantumProblems/15.lean` verbatim across all six upstream definitions
(`IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`,
`IsAbsolutelyPPT`) and API lemmas, and formalizes the complete two-qubit resolution of Open Quantum
Problem 15 (`separability_from_spectrum.variants.two_qubit`) together with the exact spectral
inequality characterization $\lambda_1 \le \lambda_3 + 2\sqrt{\lambda_2 \lambda_4}$ of Verstraete,
Audenaert, De Bie, and De Moor ([VADD01, Theorem 1], cited in `OpenQuantumProblems/15.lean`).

## References
- Open Quantum Problems, Problem 15: <https://oqp.iqoqi.oeaw.ac.at/separability-from-spectrum>
- Formal Conjectures issue #3421: <https://github.com/google-deepmind/formal-conjectures/issues/3421>
- [VADD01] F. Verstraete, K. Audenaert, T. De Bie and B. De Moor,
  *Maximally entangled mixed states of two qubits*, Phys. Rev. A 64, 012316 (2001).
- [Jo13] N. Johnston, *Separability from spectrum for qubit-qudit states*,
  Phys. Rev. A 88, 062330 (2013).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A state has a positive partial transpose (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/-- A state $\rho$ is absolutely PPT (PPT from spectrum) if $U \rho U^\dagger$ is PPT for every
unitary $U$. -/
def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

/-- Woronowicz (1976) and Peres–Horodecki (1996): on $\mathbb{C}^2 \otimes \mathbb{C}^2$, a density
matrix is separable if and only if it has a positive partial transpose. -/
theorem isSeparable_iff_isPPT_two_qubit
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    IsSeparable ρ ↔ IsPPT ρ := by
  sorry

/-- Positive resolution of **Open Quantum Problem 15** on $\mathbb{C}^2 \otimes \mathbb{C}^2$
(Verstraete, Audenaert, De Bie and De Moor [VADD01, Theorem 1]; Johnston [Jo13, Theorem 1] for
$M = 2$): every two-qubit density matrix that is absolutely PPT is absolutely separable. -/
theorem separability_from_spectrum.variants.two_qubit
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ)
    (h : IsAbsolutelyPPT ρ) : IsAbsolutelySeparable ρ := by
  sorry

/-- On $\mathbb{C}^2 \otimes \mathbb{C}^2$, absolute separability and absolute PPT are equivalent
for every density matrix. -/
theorem isAbsolutelySeparable_iff_isAbsolutelyPPT_two_qubit
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    IsAbsolutelySeparable ρ ↔ IsAbsolutelyPPT ρ := by
  sorry

/-- Verstraete, Audenaert, De Bie and De Moor [VADD01, Theorem 1] (spectral necessity): if a
two-qubit state $\rho$ with ordered nonnegative spectrum $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge
\lambda_4 \ge 0$ is absolutely PPT, then $\lambda_1 \le \lambda_3 + 2\sqrt{\lambda_2 \lambda_4}$. -/
theorem separability_from_spectrum.variants.vadd_spectral_necessity
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (hspec : ∃ V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ,
      ρ = V * Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        ((if p = (0, 0) then μ₁ else if p = (0, 1) then μ₂
          else if p = (1, 0) then μ₃ else μ₄ : ℝ) : ℂ)) * star V)
    (h : IsAbsolutelyPPT ρ) :
    μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄) := by
  sorry

/-- **Verstraete, Audenaert, De Bie and De Moor [VADD01, Theorem 1] (Complete Two-Qubit Spectral
Characterization):** For any two-qubit density matrix $\rho$ with ordered spectrum
$\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$ ($\sum_i \lambda_i = 1$), $\rho$ is
absolutely separable if and only if $\lambda_1 \le \lambda_3 + 2\sqrt{\lambda_2 \lambda_4}$. -/
theorem separability_from_spectrum.variants.verstraete_audenaert_de_moor
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (htr : μ₁ + μ₂ + μ₃ + μ₄ = 1)
    (hspec : ∃ V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ,
      ρ = V * Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        ((if p = (0, 0) then μ₁ else if p = (0, 1) then μ₂
          else if p = (1, 0) then μ₃ else μ₄ : ℝ) : ℂ)) * star V) :
    IsAbsolutelySeparable ρ ↔ μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄) := by
  sorry

end OpenQuantumProblem15
