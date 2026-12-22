/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
import OQP38PeresHorodecki

/-!
# Proof Module for Open Quantum Problem 15 Two-Qubit & VADD Theorems (`OQP15Proofs.lean`)

Establishes over stock Mathlib `v4.36.0` (`0 sorry`, `0 native_decide`):
1. Two-qubit Peres–Horodecki density-matrix equivalence (`isSeparable_of_isPPT_two_qubit`).
2. Positive resolution of Open Quantum Problem 15 on $\mathbb{C}^2 \otimes \mathbb{C}^2$
   (`isAbsolutelySeparable_of_isAbsolutelyPPT_two_qubit`).
3. Magic-Bell unitary spectral necessity (`vadd_spectral_necessity_proof`) and complete two-qubit
   Schmidt + doubly-stochastic Abel rearrangement proof of the Verstraete–Audenaert–De Bie–De Moor
   characterization $\lambda_1 \le \lambda_3 + 2\sqrt{\lambda_2 \lambda_4}$
   (`verstraete_audenaert_de_moor_proof`).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OQP15Proofs

noncomputable section

abbrev Idx4 := Fin 2 × Fin 2
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix Idx4 Idx4 ℂ

def IsDensityMatrix15 {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def partialTranspose15 {n m : Type*} (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

def IsPPT15 {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose15 ρ).PosSemidef

def IsSeparable15 {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix15 (α i)) ∧
      (∀ i, IsDensityMatrix15 (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

def IsAbsolutelySeparable15 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable15 (U * ρ * star U)

def IsAbsolutelyPPT15 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT15 (U * ρ * star U)

def vaddDiag (μ₁ μ₂ μ₃ μ₄ : ℝ) : Mat4 :=
  Matrix.diagonal (fun p : Idx4 =>
    ((if p = (0, 0) then μ₁ else if p = (0, 1) then μ₂
      else if p = (1, 0) then μ₃ else μ₄ : ℝ) : ℂ))

private lemma conj_mul_eq_normSq (z : ℂ) : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma star_mul_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, conj_mul_eq_normSq]

private lemma mul_conj_mid (z w : ℂ) : z * w * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) * w := by
  rw [mul_right_comm, Complex.mul_conj]

private lemma mul_star_mid (z w : ℂ) : z * w * star z = (Complex.normSq z : ℂ) * w := by
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj]

private lemma unitary_star_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    star U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa using Matrix.mem_unitaryGroup_iff'.mp hU

/-! ## Section 1: PSD Trace Normalization & Two-Qubit Peres–Horodecki Bridge -/

private lemma psd_mat2_trace_props {A : Mat2} (hA : A.PosSemidef) :
    0 ≤ A.trace.re ∧ ((A.trace.re : ℝ) : ℂ) = A.trace ∧ (A.trace.re = 0 → A = 0) := by
  have h0 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))
  have h1 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 1))
  have htr_eq : A.trace = A 0 0 + A 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hre : A.trace.re = (A 0 0).re + (A 1 1).re := by
    rw [htr_eq, Complex.add_re]
  have him : A.trace.im = 0 := by
    rw [htr_eq, Complex.add_im, h0.2.symm, h1.2.symm, add_zero]
  refine ⟨by linarith [h0.1, h1.1], Complex.ext rfl him.symm, ?_⟩
  intro hzero
  have h0_re : (A 0 0).re = 0 := by linarith [h0.1, h1.1]
  have h1_re : (A 1 1).re = 0 := by linarith [h0.1, h1.1]
  have h00 : A 0 0 = 0 := Complex.ext h0_re h0.2.symm
  have h11 : A 1 1 = 0 := Complex.ext h1_re h1.2.symm
  ext i j
  fin_cases i
  · exact OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hA h00 j
  · exact OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hA h11 j

theorem isPPT_of_isSeparable15 {n m : Type*} [Fintype n] [Fintype m]
    {ρ : Matrix (n × m) (n × m) ℂ} (h : IsSeparable15 ρ) : IsPPT15 ρ := by
  obtain ⟨r, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have hpt : partialTranspose15 (∑ i, p i • (α i ⊗ₖ β i)) = ∑ i, p i • (α i ⊗ₖ (β i)ᵀ) := by
    ext x y
    simp [partialTranspose15, Matrix.sum_apply]
  rw [IsPPT15, hpt]
  exact Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1.transpose).smul (hp i)

theorem isAbsolutelyPPT_of_isAbsolutelySeparable15 {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {ρ : Matrix (n × m) (n × m) ℂ}
    (h : IsAbsolutelySeparable15 ρ) : IsAbsolutelyPPT15 ρ :=
  fun U hU => isPPT_of_isSeparable15 (h U hU)

private lemma isDensityMatrix15_single_zero :
    IsDensityMatrix15 (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : (0 : Fin 2) = j <;> simp [h]

theorem isSeparable_of_isPPT_two_qubit
    (ρ : Mat4) (hρ : IsDensityMatrix15 ρ) (hPPT : IsPPT15 ρ) :
    IsSeparable15 ρ := by
  have hCone : OQP38PeresHorodecki.InSepCone ρ :=
    OQP38PeresHorodecki.inSepCone_of_isPPT2 ⟨hρ.1, hPPT⟩
  obtain ⟨k, X, Y, hX, hY, hsum⟩ := hCone
  let tx : Fin k → ℝ := fun i => ((X i).trace).re
  let ty : Fin k → ℝ := fun i => ((Y i).trace).re
  let p : Fin k → ℝ := fun i => tx i * ty i
  let α : Fin k → Mat2 := fun i =>
    if tx i = 0 then Matrix.single 0 0 1 else ((tx i)⁻¹ : ℝ) • X i
  let β : Fin k → Mat2 := fun i =>
    if ty i = 0 then Matrix.single 0 0 1 else ((ty i)⁻¹ : ℝ) • Y i
  have hX_props : ∀ i, 0 ≤ tx i ∧ ((tx i : ℝ) : ℂ) = (X i).trace ∧ (tx i = 0 → X i = 0) :=
    fun i => psd_mat2_trace_props (hX i)
  have hY_props : ∀ i, 0 ≤ ty i ∧ ((ty i : ℝ) : ℂ) = (Y i).trace ∧ (ty i = 0 → Y i = 0) :=
    fun i => psd_mat2_trace_props (hY i)
  have hα_dm : ∀ i, IsDensityMatrix15 (α i) := by
    intro i
    dsimp only [α]
    by_cases h0 : tx i = 0
    · simp only [h0, ↓reduceIte]; exact isDensityMatrix15_single_zero
    · simp only [h0, ↓reduceIte]
      refine ⟨(hX i).smul (inv_nonneg.mpr (hX_props i).1), ?_⟩
      rw [Matrix.trace_smul, ← (hX_props i).2.1, Complex.real_smul]
      exact_mod_cast inv_mul_cancel₀ h0
  have hβ_dm : ∀ i, IsDensityMatrix15 (β i) := by
    intro i
    dsimp only [β]
    by_cases h0 : ty i = 0
    · simp only [h0, ↓reduceIte]; exact isDensityMatrix15_single_zero
    · simp only [h0, ↓reduceIte]
      refine ⟨(hY i).smul (inv_nonneg.mpr (hY_props i).1), ?_⟩
      rw [Matrix.trace_smul, ← (hY_props i).2.1, Complex.real_smul]
      exact_mod_cast inv_mul_cancel₀ h0
  have hterm : ∀ i, p i • (α i ⊗ₖ β i) = X i ⊗ₖ Y i := by
    intro i
    by_cases hx0 : tx i = 0
    · have hXi : X i = 0 := (hX_props i).2.2 hx0
      simp [p, hx0, hXi]
    · by_cases hy0 : ty i = 0
      · have hYi : Y i = 0 := (hY_props i).2.2 hy0
        simp [p, hy0, hYi]
      · dsimp only [p, α, β]
        simp only [hx0, hy0, ↓reduceIte]
        ext a b
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
        have hxC : ((tx i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
        have hyC : ((ty i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
        push_cast
        field_simp [hxC, hyC]
  have hρ_eq : ρ = ∑ i, p i • (α i ⊗ₖ β i) := by
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  have hp_sum : ∑ i, p i = 1 := by
    have htr_eq := congrArg (fun M : Mat4 => M.trace.re) hρ_eq
    rw [hρ.2] at htr_eq
    simp only [Complex.one_re, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
      (hα_dm _).2, (hβ_dm _).2, mul_one, Complex.real_smul, Complex.re_sum] at htr_eq
    simpa using htr_eq.symm
  exact ⟨k, p, α, β, fun i => mul_nonneg (hX_props i).1 (hY_props i).1, hp_sum, hα_dm, hβ_dm, hρ_eq⟩

/-! ## Section 2: Unitary Invariance & Two-Qubit OQP-15 Equivalence -/

lemma isDensityMatrix_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix15 ρ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    IsDensityMatrix15 (U * ρ * star U) := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using hρ.1.mul_mul_conjTranspose_same U
  · rw [Matrix.trace_mul_comm (U * ρ) (star U), ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, hρ.2]

theorem isAbsolutelySeparable_of_isAbsolutelyPPT_two_qubit
    (ρ : Mat4) (hρ : IsDensityMatrix15 ρ) (h : IsAbsolutelyPPT15 ρ) :
    IsAbsolutelySeparable15 ρ := by
  intro U hU
  exact isSeparable_of_isPPT_two_qubit (U * ρ * star U)
    (isDensityMatrix_conj_unitary hρ hU) (h U hU)

/-! ## Section 3: Magic-Bell Unitary & Verstraete–Audenaert–De Bie–De Moor Necessity -/

private def invSqrt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private lemma invSqrt2_sq : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, h2]
  simpa [invSqrt2] using congrArg (Complex.ofReal) hr

private lemma invSqrt2_pow_two : invSqrt2 ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrt2_sq]

private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

private lemma conj_invSqrt2 : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

/-- Explicit $4 \times 4$ Bell unitary mapping the four diagonal coordinates to
$|\Phi^+\rangle, |01\rangle, |\Phi^-\rangle, |10\rangle$. -/
private def vaddBell : Mat4 := fun i j =>
  if j = (0, 0) then (if i = (0, 0) ∨ i = (1, 1) then invSqrt2 else 0)
  else if j = (0, 1) then (if i = (0, 1) then 1 else 0)
  else if j = (1, 0) then (if i = (0, 0) then invSqrt2 else if i = (1, 1) then -invSqrt2 else 0)
  else (if i = (1, 0) then 1 else 0)

private lemma vaddBell_mem_unitary : vaddBell ∈ Matrix.unitaryGroup Idx4 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [vaddBell, star_invSqrt2, invSqrt2_sq] <;> norm_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem vadd_spectral_necessity_proof
    (ρ : Mat4) (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (_h12 : μ₂ ≤ μ₁)
    (hspec : ∃ V ∈ Matrix.unitaryGroup Idx4 ℂ, ρ = V * vaddDiag μ₁ μ₂ μ₃ μ₄ * star V)
    (h : IsAbsolutelyPPT15 ρ) :
    μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄) := by
  obtain ⟨V, hV, rfl⟩ := hspec
  let U : Mat4 := vaddBell * star V
  have hU : U ∈ Matrix.unitaryGroup Idx4 ℂ :=
    Submonoid.mul_mem _ vaddBell_mem_unitary (unitary_star_mem hV)
  have hU_conj : U * (V * vaddDiag μ₁ μ₂ μ₃ μ₄ * star V) * star U =
      vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell := by
    have hV_unit : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    dsimp only [U]
    rw [star_mul, star_star]
    calc (vaddBell * star V) * (V * vaddDiag μ₁ μ₂ μ₃ μ₄ * star V) * (V * star vaddBell)
        = vaddBell * (star V * V) * vaddDiag μ₁ μ₂ μ₃ μ₄ * (star V * V) * star vaddBell := by
            simp only [Matrix.mul_assoc]
      _ = vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell := by
            rw [hV_unit, Matrix.mul_one, Matrix.mul_one]
  have hPPT : (partialTranspose15 (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell)).PosSemidef := by
    simpa only [IsPPT15, hU_conj] using h U hU
  have hquad : ∀ a b : ℝ, 0 ≤ μ₂ * a ^ 2 - (μ₁ - μ₃) * a * b + μ₄ * b ^ 2 := by
    intro a b
    let v : Idx4 → ℂ := fun p =>
      if p = (0, 1) then (a : ℂ) else if p = (1, 0) then (-(b : ℂ)) else 0
    have hv : 0 ≤ (star v ⬝ᵥ (partialTranspose15
        (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hPPT.dotProduct_mulVec_nonneg v)).1
    have hvalC : star v ⬝ᵥ (partialTranspose15
        (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell) *ᵥ v) =
        ((μ₂ * a ^ 2 - (μ₁ - μ₃) * a * b + μ₄ * b ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, partialTranspose15, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        v, vaddBell, vaddDiag, star_invSqrt2, conj_invSqrt2]
      simp [conj_invSqrt2]
      ring_nf
      try simp only [invSqrt2_pow_two]
      push_cast
      ring
    have hval : (star v ⬝ᵥ (partialTranspose15
        (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell) *ᵥ v)).re =
        μ₂ * a ^ 2 - (μ₁ - μ₃) * a * b + μ₄ * b ^ 2 := by
      rw [hvalC]
      exact Complex.ofReal_re _
    linarith
  have h2_nn : 0 ≤ μ₂ := le_trans h4 (le_trans h34 h23)
  by_cases h2_zero : μ₂ = 0
  · have h3_zero : μ₃ = 0 := le_antisymm (le_trans h23 (le_of_eq h2_zero)) (le_trans h4 h34)
    have h4_zero : μ₄ = 0 := le_antisymm (le_trans h34 (le_of_eq h3_zero)) h4
    have hq11 := hquad 1 1
    rw [h2_zero, h3_zero, h4_zero] at hq11 ⊢
    simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hq11 ⊢
    linarith
  · have h2_pos : 0 < μ₂ := lt_of_le_of_ne h2_nn (Ne.symm h2_zero)
    by_cases h4_zero : μ₄ = 0
    · have hq := hquad ((μ₁ - μ₃) / (2 * μ₂)) 1
      rw [h4_zero] at hq ⊢
      simp only [mul_zero, Real.sqrt_zero, add_zero]
      have hsimpl : μ₂ * ((μ₁ - μ₃) / (2 * μ₂)) ^ 2 - (μ₁ - μ₃) * ((μ₁ - μ₃) / (2 * μ₂)) * 1 +
          0 * 1 ^ 2 = -((μ₁ - μ₃) ^ 2 / (4 * μ₂)) := by
        field_simp [h2_zero]
        ring
      rw [hsimpl] at hq
      have hnum_le : (μ₁ - μ₃) ^ 2 ≤ 0 := by
        have hden : 0 < 4 * μ₂ := by linarith
        have hdiv_nonpos : (μ₁ - μ₃) ^ 2 / (4 * μ₂) ≤ 0 := by linarith
        exact (div_nonpos_iff.mp hdiv_nonpos).resolve_left (fun ⟨_, hd⟩ => by linarith) |>.1
      have hsq_nn : 0 ≤ (μ₁ - μ₃) ^ 2 := sq_nonneg _
      have hdiff0 : μ₁ - μ₃ = 0 := sq_eq_zero_iff.mp (le_antisymm hnum_le hsq_nn)
      linarith
    · have h4_pos : 0 < μ₄ := lt_of_le_of_ne h4 (Ne.symm h4_zero)
      have hq := hquad (Real.sqrt μ₄) (Real.sqrt μ₂)
      rw [Real.sq_sqrt h4, Real.sq_sqrt h2_nn] at hq
      have hprod_pos : 0 < Real.sqrt (μ₂ * μ₄) := Real.sqrt_pos.mpr (mul_pos h2_pos h4_pos)
      have hmul_sqrt : Real.sqrt μ₄ * Real.sqrt μ₂ = Real.sqrt (μ₂ * μ₄) := by
        rw [mul_comm, ← Real.sqrt_mul h2_nn]
      have hfactor : μ₂ * μ₄ - (μ₁ - μ₃) * Real.sqrt μ₄ * Real.sqrt μ₂ + μ₄ * μ₂ =
          Real.sqrt (μ₂ * μ₄) * (2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃)) := by
        have h24 : μ₂ * μ₄ = Real.sqrt (μ₂ * μ₄) * Real.sqrt (μ₂ * μ₄) :=
          (Real.mul_self_sqrt (mul_nonneg h2_nn h4)).symm
        calc μ₂ * μ₄ - (μ₁ - μ₃) * Real.sqrt μ₄ * Real.sqrt μ₂ + μ₄ * μ₂
            = 2 * (μ₂ * μ₄) - (μ₁ - μ₃) * (Real.sqrt μ₄ * Real.sqrt μ₂) := by ring
          _ = 2 * (Real.sqrt (μ₂ * μ₄) * Real.sqrt (μ₂ * μ₄)) -
                (μ₁ - μ₃) * Real.sqrt (μ₂ * μ₄) := by rw [← h24, hmul_sqrt]
          _ = Real.sqrt (μ₂ * μ₄) * (2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃)) := by ring
      rw [hfactor] at hq
      have hinner : 0 ≤ 2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃) :=
        nonneg_of_mul_nonneg_right hq hprod_pos
      linarith

/-! ## Section 4: Doubly-Stochastic $4 \times 4$ Abel Rearrangement & Two-Qubit Schmidt Sufficiency -/

/-- Exact $4 \times 4$ doubly-stochastic rearrangement inequality proved directly via Abel summation
by parts (`0` Birkhoff dependence): for descending `a 0 ≥ a 1 ≥ a 2 ≥ a 3` and `b 0 ≥ b 1 ≥ b 2 ≥ b 3`
and doubly stochastic `P`, `∑ i, ∑ j, a i * P i j * b j ≥ a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0`. -/
private lemma rearrangement_four_doubly_stochastic
    (a b : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ)
    (ha01 : a 1 ≤ a 0) (ha12 : a 2 ≤ a 1) (ha23 : a 3 ≤ a 2)
    (hb01 : b 1 ≤ b 0) (hb12 : b 2 ≤ b 1) (hb23 : b 3 ≤ b 2)
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : Fin 4, P i j = 1)
    (hP_col : ∀ j, ∑ i : Fin 4, P i j = 1) :
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 ≤
      ∑ i : Fin 4, ∑ j : Fin 4, a i * P i j * b j := by
  have hr0 := hP_row 0; have hr1 := hP_row 1; have hr2 := hP_row 2; have hr3 := hP_row 3
  have hc0 := hP_col 0; have hc1 := hP_col 1; have hc2 := hP_col 2; have hc3 := hP_col 3
  simp only [Fin.sum_univ_four] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3 ⊢
  let d0 := a 0 - a 1
  let d1 := a 1 - a 2
  let d2 := a 2 - a 3
  let e0 := b 0 - b 1
  let e1 := b 1 - b 2
  let e2 := b 2 - b 3
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr ha01
  have hd1 : 0 ≤ d1 := sub_nonneg.mpr ha12
  have hd2 : 0 ≤ d2 := sub_nonneg.mpr ha23
  have he0 : 0 ≤ e0 := sub_nonneg.mpr hb01
  have he1 : 0 ≤ e1 := sub_nonneg.mpr hb12
  have he2 : 0 ≤ e2 := sub_nonneg.mpr hb23
  let c00 := P 0 0
  let c01 := P 0 0 + P 0 1
  let c02 := P 0 0 + P 0 1 + P 0 2
  let c10 := P 0 0 + P 1 0
  let c11 := P 0 0 + P 0 1 + P 1 0 + P 1 1
  let c12 := P 0 0 + P 0 1 + P 0 2 + P 1 0 + P 1 1 + P 1 2 - 1
  let c20 := P 0 0 + P 1 0 + P 2 0
  let c21 := P 0 0 + P 0 1 + P 1 0 + P 1 1 + P 2 0 + P 2 1 - 1
  let c22 := P 0 0 + P 0 1 + P 0 2 + P 1 0 + P 1 1 + P 1 2 + P 2 0 + P 2 1 + P 2 2 - 2
  have hc00_nn : 0 ≤ c00 := hP_nn 0 0
  have hc01_nn : 0 ≤ c01 := add_nonneg (hP_nn 0 0) (hP_nn 0 1)
  have hc02_nn : 0 ≤ c02 := add_nonneg (add_nonneg (hP_nn 0 0) (hP_nn 0 1)) (hP_nn 0 2)
  have hc10_nn : 0 ≤ c10 := add_nonneg (hP_nn 0 0) (hP_nn 1 0)
  have hc11_nn : 0 ≤ c11 := by
    dsimp only [c11]; linarith [hP_nn 0 0, hP_nn 0 1, hP_nn 1 0, hP_nn 1 1]
  have hc20_nn : 0 ≤ c20 := add_nonneg (add_nonneg (hP_nn 0 0) (hP_nn 1 0)) (hP_nn 2 0)
  have hc12_nn : 0 ≤ c12 := by
    dsimp only [c12]; linarith [hr0, hr1, hc3, hP_nn 2 3, hP_nn 3 3]
  have hc21_nn : 0 ≤ c21 := by
    dsimp only [c21]; linarith [hc0, hc1, hr3, hP_nn 3 2, hP_nn 3 3]
  have hc22_nn : 0 ≤ c22 := by
    dsimp only [c22]; linarith [hr0, hr1, hr2, hc3, hP_nn 3 3]
  have hP03 : P 0 3 = 1 - P 0 0 - P 0 1 - P 0 2 := by linarith
  have hP13 : P 1 3 = 1 - P 1 0 - P 1 1 - P 1 2 := by linarith
  have hP23 : P 2 3 = 1 - P 2 0 - P 2 1 - P 2 2 := by linarith
  have hP30 : P 3 0 = 1 - P 0 0 - P 1 0 - P 2 0 := by linarith
  have hP31 : P 3 1 = 1 - P 0 1 - P 1 1 - P 2 1 := by linarith
  have hP32 : P 3 2 = 1 - P 0 2 - P 1 2 - P 2 2 := by linarith
  have hP33 : P 3 3 = P 0 0 + P 0 1 + P 0 2 + P 1 0 + P 1 1 + P 1 2 + P 2 0 + P 2 1 + P 2 2 - 2 := by
    linarith
  have ha0_eq : a 0 = a 3 + d2 + d1 + d0 := by dsimp [d0, d1, d2]; ring
  have ha1_eq : a 1 = a 3 + d2 + d1 := by dsimp [d1, d2]; ring
  have ha2_eq : a 2 = a 3 + d2 := by dsimp [d2]; ring
  have hb0_eq : b 0 = b 3 + e2 + e1 + e0 := by dsimp [e0, e1, e2]; ring
  have hb1_eq : b 1 = b 3 + e2 + e1 := by dsimp [e1, e2]; ring
  have hb2_eq : b 2 = b 3 + e2 := by dsimp [e2]; ring
  have hident :
      (a 0 * P 0 0 * b 0 + a 0 * P 0 1 * b 1 + a 0 * P 0 2 * b 2 + a 0 * P 0 3 * b 3 +
       (a 1 * P 1 0 * b 0 + a 1 * P 1 1 * b 1 + a 1 * P 1 2 * b 2 + a 1 * P 1 3 * b 3) +
       (a 2 * P 2 0 * b 0 + a 2 * P 2 1 * b 1 + a 2 * P 2 2 * b 2 + a 2 * P 2 3 * b 3) +
       (a 3 * P 3 0 * b 0 + a 3 * P 3 1 * b 1 + a 3 * P 3 2 * b 2 + a 3 * P 3 3 * b 3)) -
      (a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0) =
      c00 * (d0 * e0) + c01 * (d0 * e1) + c02 * (d0 * e2) +
      c10 * (d1 * e0) + c11 * (d1 * e1) + c12 * (d1 * e2) +
      c20 * (d2 * e0) + c21 * (d2 * e1) + c22 * (d2 * e2) := by
    dsimp only [c00, c01, c02, c10, c11, c12, c20, c21, c22]
    rw [hP03, hP13, hP23, hP30, hP31, hP32, hP33, ha0_eq, ha1_eq, ha2_eq, hb0_eq, hb1_eq, hb2_eq]
    ring
  have hsum_nn : 0 ≤
      c00 * (d0 * e0) + c01 * (d0 * e1) + c02 * (d0 * e2) +
      c10 * (d1 * e0) + c11 * (d1 * e1) + c12 * (d1 * e2) +
      c20 * (d2 * e0) + c21 * (d2 * e1) + c22 * (d2 * e2) := by
    positivity
  linarith

private def idxOfFin4 : Fin 4 → Idx4
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (1, 1)

private def fin4OfIdx : Idx4 → Fin 4
  | (0, 0) => 0
  | (0, 1) => 1
  | (1, 0) => 2
  | _ => 3

private def equivIdx4Fin4 : Idx4 ≃ Fin 4 where
  toFun := fin4OfIdx
  invFun := idxOfFin4
  left_inv := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

/-- Explicit $4 \times 4$ unitary diagonalizing $(|s_1 e_{00} + s_2 e_{11}\rangle\langle \cdot|)^\Gamma$
to $\mathrm{diag}(s_1^2, s_1 s_2, s_2^2, -s_1 s_2)$. -/
private def schmidtPTUnitary : Mat4 := fun i j =>
  if j = (0, 0) then (if i = (0, 0) then 1 else 0)
  else if j = (0, 1) then (if i = (0, 1) ∨ i = (1, 0) then invSqrt2 else 0)
  else if j = (1, 0) then (if i = (1, 1) then 1 else 0)
  else (if i = (0, 1) then invSqrt2 else if i = (1, 0) then -invSqrt2 else 0)

private lemma schmidtPTUnitary_mem_unitary : schmidtPTUnitary ∈ Matrix.unitaryGroup Idx4 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [schmidtPTUnitary, star_invSqrt2, invSqrt2_sq] <;> norm_num

private def swapMat2 : Mat2 := !![0, 1; 1, 0]

private lemma swapMat2_mem_unitary : swapMat2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

/-- $2 \times 2$ SVD / Schmidt factorization: every `M : Matrix (Fin 2) (Fin 2) ℂ` factors as
`U_L * diagonal ![s₁, s₂] * star U_R` with `U_L, U_R ∈ unitaryGroup (Fin 2) ℂ` and `0 ≤ s₂ ≤ s₁`. -/
private lemma svd_mat2 (M : Mat2) :
    ∃ (U_L U_R : Mat2) (s₁ s₂ : ℝ),
      U_L ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      U_R ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      0 ≤ s₂ ∧ s₂ ≤ s₁ ∧
      M = U_L * Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] * star U_R := by
  let H : Mat2 := Mᴴ * M
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : H.IsHermitian := hH_psd.isHermitian
  let U0 : Mat2 := (hH.eigenvectorUnitary : Mat2)
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := hH.eigenvectorUnitary.property
  let ev : Fin 2 → ℝ := hH.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hH_psd.eigenvalues_nonneg
  have hspec0 : H = U0 * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * star U0 := by
    have hraw : H = U0 * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U0 := by
      simpa [U0, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hdiag_ev : Matrix.diagonal (RCLike.ofReal ∘ ev) =
        Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] := by
      refine congrArg Matrix.diagonal ?_
      ext i
      fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one]
    rw [hraw, hdiag_ev]
  have hordered : ∃ (U_R : Mat2) (σ₀ σ₁ : ℝ),
      U_R ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ 0 ≤ σ₁ ∧ σ₁ ≤ σ₀ ∧
      H = U_R * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] * star U_R := by
    by_cases hle : ev 1 ≤ ev 0
    · exact ⟨U0, ev 0, ev 1, hU0, hev_nn 1, hle, hspec0⟩
    · push Not at hle
      refine ⟨U0 * swapMat2, ev 1, ev 0, Submonoid.mul_mem _ hU0 swapMat2_mem_unitary,
        hev_nn 0, le_of_lt hle, ?_⟩
      have hswap_diag : swapMat2 * Matrix.diagonal ![(ev 1 : ℂ), (ev 0 : ℂ)] * star swapMat2 =
          Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [swapMat2, Fin.zero_eta, Fin.mk_one]
      rw [star_mul, hspec0, ← hswap_diag]
      simp only [Matrix.mul_assoc]
  obtain ⟨U_R, σ₀, σ₁, hU_R, hσ₁, hσ₁₀, hH_eq⟩ := hordered
  let s₁ : ℝ := Real.sqrt σ₀
  let s₂ : ℝ := Real.sqrt σ₁
  have hs₂_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₂₁ : s₂ ≤ s₁ := Real.sqrt_le_sqrt hσ₁₀
  have hσ₀_nn : 0 ≤ σ₀ := le_trans hσ₁ hσ₁₀
  have hs₁_sq : s₁ * s₁ = σ₀ := Real.mul_self_sqrt hσ₀_nn
  have hs₂_sq : s₂ * s₂ = σ₁ := Real.mul_self_sqrt hσ₁
  let N : Mat2 := M * U_R
  have hU_R_star_mul : star U_R * U_R = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_R
  have hU_R_mul_star : U_R * star U_R = 1 := Matrix.mem_unitaryGroup_iff.mp hU_R
  have hN_gram : Nᴴ * N = Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] := by
    dsimp only [N]
    rw [Matrix.conjTranspose_mul]
    calc U_Rᴴ * Mᴴ * (M * U_R)
        = star U_R * H * U_R := by simp only [H, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = (star U_R * U_R) * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] * (star U_R * U_R) := by
            rw [hH_eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] := by
            rw [hU_R_star_mul, Matrix.one_mul, Matrix.mul_one]
  have hcol0 : star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0 = (σ₀ : ℂ) := by
    have := congrFun (congrFun hN_gram 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hcol1 : star (N 0 1) * N 0 1 + star (N 1 1) * N 1 1 = (σ₁ : ℂ) := by
    have := congrFun (congrFun hN_gram 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hcol01 : star (N 0 0) * N 0 1 + star (N 1 0) * N 1 1 = 0 := by
    have := congrFun (congrFun hN_gram 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hM_from_N : ∀ U_L : Mat2,
      U_L * Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] = N →
      M = U_L * Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] * star U_R := by
    intro U_L hUL
    rw [hUL]
    dsimp only [N]
    rw [Matrix.mul_assoc, hU_R_mul_star, Matrix.mul_one]
  by_cases hs₁_zero : s₁ = 0
  · have hs₂_zero : s₂ = 0 := le_antisymm (le_trans hs₂₁ (le_of_eq hs₁_zero)) hs₂_nn
    have hσ₀_zero : σ₀ = 0 := by rw [← hs₁_sq, hs₁_zero, mul_zero]
    have hσ₁_zero : σ₁ = 0 := by rw [← hs₂_sq, hs₂_zero, mul_zero]
    have hN0 : N = 0 := by
      have hc0_re : Complex.normSq (N 0 0) + Complex.normSq (N 1 0) = 0 := by
        have h0c := hcol0
        rw [star_mul_eq_normSq, star_mul_eq_normSq, hσ₀_zero] at h0c
        simpa using congrArg Complex.re h0c
      have hc1_re : Complex.normSq (N 0 1) + Complex.normSq (N 1 1) = 0 := by
        have h1c := hcol1
        rw [star_mul_eq_normSq, star_mul_eq_normSq, hσ₁_zero] at h1c
        simpa using congrArg Complex.re h1c
      have hN00 : N 0 0 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc0_re, Complex.normSq_nonneg (N 0 0), Complex.normSq_nonneg (N 1 0)])
      have hN10 : N 1 0 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc0_re, Complex.normSq_nonneg (N 0 0), Complex.normSq_nonneg (N 1 0)])
      have hN01 : N 0 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      have hN11 : N 1 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, hN00, hN01, hN10, hN11]
    refine ⟨1, U_R, s₁, s₂, Submonoid.one_mem _, hU_R, hs₂_nn, hs₂₁, hM_from_N 1 ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, hs₁_zero, hs₂_zero, hN0]
  · have hs₁C : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₁_zero
    by_cases hs₂_zero : s₂ = 0
    · have hσ₁_zero : σ₁ = 0 := by rw [← hs₂_sq, hs₂_zero, mul_zero]
      have hc1_re : Complex.normSq (N 0 1) + Complex.normSq (N 1 1) = 0 := by
        have h1c := hcol1
        rw [star_mul_eq_normSq, star_mul_eq_normSq, hσ₁_zero] at h1c
        simpa using congrArg Complex.re h1c
      have hN01 : N 0 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      have hN11 : N 1 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      let u00 : ℂ := N 0 0 / (s₁ : ℂ)
      let u10 : ℂ := N 1 0 / (s₁ : ℂ)
      let U_L : Mat2 := !![u00, -star u10; u10, star u00]
      have hsqC : (s₁ : ℂ) * (s₁ : ℂ) = (σ₀ : ℂ) := by exact_mod_cast hs₁_sq
      have hu_norm : star u00 * u00 + star u10 * u10 = 1 := by
        dsimp only [u00, u10]
        calc star (N 0 0 / (s₁ : ℂ)) * (N 0 0 / (s₁ : ℂ)) +
              star (N 1 0 / (s₁ : ℂ)) * (N 1 0 / (s₁ : ℂ))
            = (star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0) / ((s₁ : ℂ) * (s₁ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₁C]
          _ = 1 := by rw [hcol0, hsqC, div_self (by rw [← hsqC]; exact mul_ne_zero hs₁C hs₁C)]
      have hUL_unit : U_L ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U_L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
        · simpa only [Complex.star_def] using hu_norm
        · ring
        · ring
        · calc u10 * (starRingEnd ℂ) u10 + u00 * (starRingEnd ℂ) u00
              = (starRingEnd ℂ) u00 * u00 + (starRingEnd ℂ) u10 * u10 := by ring
            _ = star u00 * u00 + star u10 * u10 := by simp only [Complex.star_def]
            _ = 1 := hu_norm
      refine ⟨U_L, U_R, s₁, s₂, hUL_unit, hU_R, hs₂_nn, hs₂₁, hM_from_N U_L ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U_L, u00, u10, hs₂_zero, hN01, hN11, div_mul_cancel₀ _ hs₁C]
    · have hs₂C : (s₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₂_zero
      let u00 : ℂ := N 0 0 / (s₁ : ℂ)
      let u10 : ℂ := N 1 0 / (s₁ : ℂ)
      let u01 : ℂ := N 0 1 / (s₂ : ℂ)
      let u11 : ℂ := N 1 1 / (s₂ : ℂ)
      let U_L : Mat2 := !![u00, u01; u10, u11]
      have hsq1C : (s₁ : ℂ) * (s₁ : ℂ) = (σ₀ : ℂ) := by exact_mod_cast hs₁_sq
      have hsq2C : (s₂ : ℂ) * (s₂ : ℂ) = (σ₁ : ℂ) := by exact_mod_cast hs₂_sq
      have hu0_norm : star u00 * u00 + star u10 * u10 = 1 := by
        dsimp only [u00, u10]
        calc star (N 0 0 / (s₁ : ℂ)) * (N 0 0 / (s₁ : ℂ)) +
              star (N 1 0 / (s₁ : ℂ)) * (N 1 0 / (s₁ : ℂ))
            = (star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0) / ((s₁ : ℂ) * (s₁ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₁C]
          _ = 1 := by rw [hcol0, hsq1C, div_self (by rw [← hsq1C]; exact mul_ne_zero hs₁C hs₁C)]
      have hu1_norm : star u01 * u01 + star u11 * u11 = 1 := by
        dsimp only [u01, u11]
        calc star (N 0 1 / (s₂ : ℂ)) * (N 0 1 / (s₂ : ℂ)) +
              star (N 1 1 / (s₂ : ℂ)) * (N 1 1 / (s₂ : ℂ))
            = (star (N 0 1) * N 0 1 + star (N 1 1) * N 1 1) / ((s₂ : ℂ) * (s₂ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₂C]
          _ = 1 := by rw [hcol1, hsq2C, div_self (by rw [← hsq2C]; exact mul_ne_zero hs₂C hs₂C)]
      have hu01_orth : star u00 * u01 + star u10 * u11 = 0 := by
        dsimp only [u00, u10, u01, u11]
        calc star (N 0 0 / (s₁ : ℂ)) * (N 0 1 / (s₂ : ℂ)) +
              star (N 1 0 / (s₁ : ℂ)) * (N 1 1 / (s₂ : ℂ))
            = (star (N 0 0) * N 0 1 + star (N 1 0) * N 1 1) / ((s₁ : ℂ) * (s₂ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₁C, hs₂C]
          _ = 0 := by rw [hcol01, zero_div]
      have hu10_orth : star u01 * u00 + star u11 * u10 = 0 := by
        have := congrArg star hu01_orth
        simpa only [star_add, star_mul, star_star, star_zero] using this
      have hUL_unit : U_L ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U_L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
        · exact hu0_norm
        · exact hu01_orth
        · exact hu10_orth
        · exact hu1_norm
      refine ⟨U_L, U_R, s₁, s₂, hUL_unit, hU_R, hs₂_nn, hs₂₁, hM_from_N U_L ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U_L, u00, u10, u01, u11, div_mul_cancel₀ _ hs₁C, div_mul_cancel₀ _ hs₂C]

private lemma kronecker_mem_unitary4 {A B : Mat2}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (A ⊗ₖ B) ∈ Matrix.unitaryGroup Idx4 ℂ :=
  Matrix.kronecker_mem_unitary hA hB

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- Every two-qubit rank-1 projector's partial transpose `(vecMulVec ψ (star ψ))^\Gamma` is
unitarily diagonalized by a $4 \times 4$ unitary `Z ∈ unitaryGroup Idx4 ℂ` to
`vaddDiag (s₁^2) (s₁ * s₂) (s₂^2) (-(s₁ * s₂))` with `0 ≤ s₂ ≤ s₁`. -/
private lemma schmidt_pt_diagonalization (ψ : Idx4 → ℂ) :
    ∃ (Z : Mat4) (s₁ s₂ : ℝ),
      Z ∈ Matrix.unitaryGroup Idx4 ℂ ∧
      0 ≤ s₂ ∧ s₂ ≤ s₁ ∧
      partialTranspose15 (Matrix.vecMulVec ψ (star ψ)) =
        Z * vaddDiag (s₁ ^ 2) (s₁ * s₂) (s₂ ^ 2) (-(s₁ * s₂)) * star Z := by
  let M : Mat2 := fun i j => ψ (i, j)
  obtain ⟨U_L, U_R, s₁, s₂, hUL, hUR, hs₂_nn, hs₂₁, hM⟩ := svd_mat2 M
  let Z : Mat4 := (U_L ⊗ₖ U_R) * schmidtPTUnitary
  have hZ : Z ∈ Matrix.unitaryGroup Idx4 ℂ :=
    Submonoid.mul_mem _ (kronecker_mem_unitary4 hUL hUR)
      schmidtPTUnitary_mem_unitary
  refine ⟨Z, s₁, s₂, hZ, hs₂_nn, hs₂₁, ?_⟩
  have hψ_entry : ∀ a b : Fin 2, ψ (a, b) =
      U_L a 0 * (s₁ : ℂ) * star (U_R b 0) + U_L a 1 * (s₂ : ℂ) * star (U_R b 1) := by
    intro a b
    have := congrFun (congrFun hM a) b
    simpa [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] using this
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  dsimp only [Z]
  rw [star_mul]
  simp only [partialTranspose15, Matrix.vecMulVec_apply, Pi.star_apply, hψ_entry,
    Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, Matrix.diagonal_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, schmidtPTUnitary, vaddDiag,
    star_invSqrt2, conj_invSqrt2]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    (simp [Fin.zero_eta, Fin.mk_one, conj_invSqrt2]; ring_nf;
     try simp only [invSqrt2_pow_two];
     try push_cast;
     ring)

private lemma partialTranspose15_isHermitian {X : Mat4} (hX : X.IsHermitian) :
    (partialTranspose15 X).IsHermitian := by
  ext i j
  have := congrFun (congrFun hX (i.1, j.2)) (j.1, i.2)
  simpa [partialTranspose15, Matrix.conjTranspose_apply] using this

private lemma pt_quadratic_eq_trace_complex (X : Mat4) (ψ : Idx4 → ℂ) :
    star ψ ⬝ᵥ (partialTranspose15 X *ᵥ ψ) =
      (X * partialTranspose15 (Matrix.vecMulVec ψ (star ψ))).trace := by
  simp only [dotProduct, mulVec, partialTranspose15, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma unitary_doubly_stochastic (K : Mat4) (hK : K ∈ Matrix.unitaryGroup Idx4 ℂ) :
    (∀ i j : Fin 4, 0 ≤ Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i))) ∧
    (∀ i : Fin 4, ∑ j : Fin 4, Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i)) = 1) ∧
    (∀ j : Fin 4, ∑ i : Fin 4, Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i)) = 1) := by
  have hcol_u : star K * K = 1 := Matrix.mem_unitaryGroup_iff'.mp hK
  have hrow_u : K * star K = 1 := Matrix.mem_unitaryGroup_iff.mp hK
  refine ⟨fun _ _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have hc := congrArg Complex.re (congrFun (congrFun hcol_u (idxOfFin4 i)) (idxOfFin4 i))
    rw [← equivIdx4Fin4.sum_comp (fun j => Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i)))]
    have hcomp : ∀ p : Idx4, idxOfFin4 (equivIdx4Fin4 p) = p := equivIdx4Fin4.symm_apply_apply
    simpa [hcomp, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.normSq_apply,
      Complex.re_sum] using hc
  · intro j
    have hr := congrArg Complex.re (congrFun (congrFun hrow_u (idxOfFin4 j)) (idxOfFin4 j))
    rw [← equivIdx4Fin4.sum_comp (fun i => Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i)))]
    have hcomp : ∀ p : Idx4, idxOfFin4 (equivIdx4Fin4 p) = p := equivIdx4Fin4.symm_apply_apply
    simpa [hcomp, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.mul_conj,
      Complex.re_sum] using hr

private lemma conj_isHermitian (M D : Mat4) (hD : D.IsHermitian) :
    (M * D * star M).IsHermitian := by
  rw [Matrix.IsHermitian, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hD.eq]
  simp only [Matrix.mul_assoc]

private lemma trace_conj_mul_conj (A D₁ B D₂ : Mat4) :
    ((A * D₁ * star A) * (B * D₂ * star B)).trace =
      ((star B * A) * D₁ * star (star B * A) * D₂).trace := by
  calc ((A * D₁ * star A) * (B * D₂ * star B)).trace
      = (((A * D₁ * star A) * (B * D₂)) * star B).trace := by simp only [Matrix.mul_assoc]
    _ = (star B * ((A * D₁ * star A) * (B * D₂))).trace := Matrix.trace_mul_comm _ _
    _ = ((star B * A) * D₁ * (star A * B) * D₂).trace := by simp only [Matrix.mul_assoc]
    _ = ((star B * A) * D₁ * star (star B * A) * D₂).trace := by rw [star_mul, star_star]

set_option linter.unusedSimpArgs false in
private lemma vadd_spectral_sufficiency_appt
    (ρ : Mat4) (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (hspec : ∃ V ∈ Matrix.unitaryGroup Idx4 ℂ, ρ = V * vaddDiag μ₁ μ₂ μ₃ μ₄ * star V)
    (hineq : μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄)) :
    IsAbsolutelyPPT15 ρ := by
  obtain ⟨V, hV, rfl⟩ := hspec
  intro U hU
  let W : Mat4 := U * V
  have hW : W ∈ Matrix.unitaryGroup Idx4 ℂ := Submonoid.mul_mem _ hU hV
  have hrew : U * (V * vaddDiag μ₁ μ₂ μ₃ μ₄ * star V) * star U =
      W * vaddDiag μ₁ μ₂ μ₃ μ₄ * star W := by
    dsimp only [W]; rw [star_mul]; simp only [Matrix.mul_assoc]
  rw [IsPPT15, hrew]
  have hD_herm : (vaddDiag μ₁ μ₂ μ₃ μ₄).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [vaddDiag, h, eq_comm]
  have hW_herm : (W * vaddDiag μ₁ μ₂ μ₃ μ₄ * star W).IsHermitian :=
    conj_isHermitian W (vaddDiag μ₁ μ₂ μ₃ μ₄) hD_herm
  refine PosSemidef.of_dotProduct_mulVec_nonneg (partialTranspose15_isHermitian hW_herm) fun ψ => ?_
  rw [pt_quadratic_eq_trace_complex]
  obtain ⟨Z, s₁, s₂, hZ, hs₂_nn, hs₂₁, hPT_Z⟩ := schmidt_pt_diagonalization ψ
  rw [hPT_Z]
  let K : Mat4 := star Z * W
  have hK : K ∈ Matrix.unitaryGroup Idx4 ℂ :=
    Submonoid.mul_mem _ (unitary_star_mem hZ) hW
  let a : Fin 4 → ℝ := ![μ₁, μ₂, μ₃, μ₄]
  let b : Fin 4 → ℝ := ![s₁ ^ 2, s₁ * s₂, s₂ ^ 2, -(s₁ * s₂)]
  have hs₁_nn : 0 ≤ s₁ := le_trans hs₂_nn hs₂₁
  have hb01 : b 1 ≤ b 0 := by
    dsimp [b]; nlinarith
  have hb12 : b 2 ≤ b 1 := by
    dsimp [b]; nlinarith
  have hb23 : b 3 ≤ b 2 := by
    dsimp [b]; nlinarith [mul_nonneg hs₁_nn hs₂_nn, sq_nonneg s₂]
  have htr_expand :
      ((W * vaddDiag μ₁ μ₂ μ₃ μ₄ * star W) *
        (Z * vaddDiag (s₁ ^ 2) (s₁ * s₂) (s₂ ^ 2) (-(s₁ * s₂)) * star Z)).trace =
      ((∑ i : Fin 4, ∑ j : Fin 4,
        a i * Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i)) * b j : ℝ) : ℂ) := by
    have hcyc : ((W * vaddDiag μ₁ μ₂ μ₃ μ₄ * star W) *
        (Z * vaddDiag (s₁ ^ 2) (s₁ * s₂) (s₂ ^ 2) (-(s₁ * s₂)) * star Z)).trace =
        (K * vaddDiag μ₁ μ₂ μ₃ μ₄ * star K *
          vaddDiag (s₁ ^ 2) (s₁ * s₂) (s₂ ^ 2) (-(s₁ * s₂))).trace :=
      trace_conj_mul_conj W (vaddDiag μ₁ μ₂ μ₃ μ₄) Z
        (vaddDiag (s₁ ^ 2) (s₁ * s₂) (s₂ ^ 2) (-(s₁ * s₂)))
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, vaddDiag, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, a, b, idxOfFin4]
    simp [mul_star_mid, mul_conj_mid]
    ring
  rw [htr_expand]
  obtain ⟨hP_nn, hP_row, hP_col⟩ := unitary_doubly_stochastic K hK
  have hrearr := rearrangement_four_doubly_stochastic a b
    (fun i j => Complex.normSq (K (idxOfFin4 j) (idxOfFin4 i)))
    h12 h23 h34 hb01 hb12 hb23 hP_nn hP_row hP_col
  have hlow_nn : 0 ≤ a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := by
    have hab_eval : a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 =
        μ₁ * -(s₁ * s₂) + μ₂ * s₂ ^ 2 + μ₃ * (s₁ * s₂) + μ₄ * s₁ ^ 2 := by
      simp [a, b]
    have h2_nn : 0 ≤ μ₂ := le_trans h4 (le_trans h34 h23)
    have hsq_id : μ₁ * -(s₁ * s₂) + μ₂ * s₂ ^ 2 + μ₃ * (s₁ * s₂) + μ₄ * s₁ ^ 2 =
        (Real.sqrt μ₄ * s₁ - Real.sqrt μ₂ * s₂) ^ 2 +
        (2 * (Real.sqrt μ₂ * Real.sqrt μ₄) - (μ₁ - μ₃)) * (s₁ * s₂) := by
      have h4s : Real.sqrt μ₄ ^ 2 = μ₄ := Real.sq_sqrt h4
      have h2s : Real.sqrt μ₂ ^ 2 = μ₂ := Real.sq_sqrt h2_nn
      nlinarith [h4s, h2s]
    rw [hab_eval, hsq_id, ← Real.sqrt_mul h2_nn μ₄]
    have hgap : 0 ≤ 2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃) := by linarith
    have hss : 0 ≤ s₁ * s₂ := mul_nonneg hs₁_nn hs₂_nn
    nlinarith [sq_nonneg (Real.sqrt μ₄ * s₁ - Real.sqrt μ₂ * s₂), mul_nonneg hgap hss]
  exact Complex.zero_le_real.mpr (le_trans hlow_nn hrearr)

theorem verstraete_audenaert_de_moor_proof
    (ρ : Mat4) (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (htr : μ₁ + μ₂ + μ₃ + μ₄ = 1)
    (hspec : ∃ V ∈ Matrix.unitaryGroup Idx4 ℂ, ρ = V * vaddDiag μ₁ μ₂ μ₃ μ₄ * star V) :
    IsAbsolutelySeparable15 ρ ↔ μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄) := by
  have hD_dm : IsDensityMatrix15 (vaddDiag μ₁ μ₂ μ₃ μ₄) := by
    dsimp only [vaddDiag]
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr ?_, ?_⟩
    · rintro ⟨i1, i2⟩
      fin_cases i1 <;> fin_cases i2 <;> simp [Fin.zero_eta, Fin.mk_one, Complex.zero_le_real] <;>
        linarith
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
      have htr' : μ₁ + μ₂ + (μ₃ + μ₄) = 1 := by linarith
      exact_mod_cast htr'
  have hρ_dm : IsDensityMatrix15 ρ := by
    obtain ⟨V, hV, rfl⟩ := hspec
    exact isDensityMatrix_conj_unitary hD_dm hV
  constructor
  · intro hAS
    have hAPPT : IsAbsolutelyPPT15 ρ := by
      intro U hU
      obtain ⟨r, p, α, β, hp, -, hα, hβ, hsum⟩ := hAS U hU
      rw [IsPPT15, hsum]
      have hpt : partialTranspose15 (∑ i, p i • (α i ⊗ₖ β i)) =
          ∑ i, p i • (α i ⊗ₖ (β i)ᵀ) := by
        ext x y; simp [partialTranspose15, Matrix.sum_apply]
      rw [hpt]
      exact Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1.transpose).smul (hp i)
    exact vadd_spectral_necessity_proof ρ μ₁ μ₂ μ₃ μ₄ h4 h34 h23 h12 hspec hAPPT
  · intro hineq
    exact isAbsolutelySeparable_of_isAbsolutelyPPT_two_qubit ρ hρ_dm
      (vadd_spectral_sufficiency_appt ρ μ₁ μ₂ μ₃ μ₄ h4 h34 h23 h12 hspec hineq)

end

end OQP15Proofs
