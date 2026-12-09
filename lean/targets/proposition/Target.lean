import Mathlib

open scoped BigOperators

/-- The one-party reduced density matrix in the computational basis. -/
noncomputable def XieYounisMeiEberlyTetrahedron.rho1 {d : ℕ}
    (ψ : (Fin 4 → Fin d) → ℂ) (i : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  fun a a' =>
    ∑ x : Fin 4 → Fin d, if x i = a then
      ψ x * star (ψ (Function.update x i a')) else 0

/-- The two-party reduced density matrix, used only for distinct parties. -/
noncomputable def XieYounisMeiEberlyTetrahedron.rho2 {d : ℕ}
    (ψ : (Fin 4 → Fin d) → ℂ) (i j : Fin 4) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun a a' =>
    ∑ x : Fin 4 → Fin d, if x i = a.1 ∧ x j = a.2 then
      ψ x * star (ψ (Function.update (Function.update x i a'.1) j a'.2)) else 0

open Classical in
/-- Base-two spectral von Neumann entropy on the Hermitian reduced matrices. -/
noncomputable def XieYounisMeiEberlyTetrahedron.entropy2 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : ℝ :=
  (if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0) / Real.log 2

/-- Factorization across a nonempty proper bipartition of the parties. -/
def XieYounisMeiEberlyTetrahedron.Biseparable {d : ℕ} (ψ : (Fin 4 → Fin d) → ℂ) : Prop :=
  ∃ X : Finset (Fin 4), X.Nonempty ∧ Xᶜ.Nonempty ∧
    ∃ φ χ : (Fin 4 → Fin d) → ℂ,
      (∀ x y, (∀ i ∈ X, x i = y i) → φ x = φ y) ∧
      (∀ x y, (∀ i ∉ X, x i = y i) → χ x = χ y) ∧
      ∀ x, ψ x = φ x * χ x

open XieYounisMeiEberlyTetrahedron (rho1 rho2 entropy2)

/-- Equations (3) and (4), with coordinates ordered AB, AC, AD, BC, BD, CD. -/
def XieYounisMeiEberlyTetrahedron.AdmissibleFill {d : ℕ}
    (ψ : (Fin 4 → Fin d) → ℂ) (σ : Fin 6 → ℝ) (ell : ℝ) : Prop :=
  (∀ k, 0 ≤ σ k) ∧
  σ 0 + σ 1 + σ 2 = entropy2 (rho1 ψ 0) ∧
  σ 0 + σ 3 + σ 4 = entropy2 (rho1 ψ 1) ∧
  σ 1 + σ 3 + σ 5 = entropy2 (rho1 ψ 2) ∧
  σ 2 + σ 4 + σ 5 = entropy2 (rho1 ψ 3) ∧
  -Real.sqrt (σ 0 * σ 5) + Real.sqrt (σ 1 * σ 4) + Real.sqrt (σ 2 * σ 3) =
    ell * entropy2 (rho2 ψ 0 1) ∧
  Real.sqrt (σ 0 * σ 5) - Real.sqrt (σ 1 * σ 4) + Real.sqrt (σ 2 * σ 3) =
    ell * entropy2 (rho2 ψ 0 2) ∧
  Real.sqrt (σ 0 * σ 5) + Real.sqrt (σ 1 * σ 4) - Real.sqrt (σ 2 * σ 3) =
    ell * entropy2 (rho2 ψ 0 3)

/-- The entropic tetrahedron volume from Equation (2). -/
noncomputable def XieYounisMeiEberlyTetrahedron.volume (σ : Fin 6 → ℝ) : ℝ :=
  let p := Real.sqrt (σ 0 * σ 5)
  let q := Real.sqrt (σ 1 * σ 4)
  let r := Real.sqrt (σ 2 * σ 3)
  Real.sqrt 2 / 3 * Real.sqrt (2 * ∑ k, σ k) *
    Real.rpow ((p + q + r) * (-p + q + r) * (p - q + r) * (p + q - r)) (1 / 4)

open XieYounisMeiEberlyTetrahedron (AdmissibleFill Biseparable volume)

/-- The zero-volume implication in the equal-local-dimension formulation. -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ ψ : (Fin 4 → Fin d) → ℂ,
    (∑ x, ‖ψ x‖ ^ 2 = 1) →
    (∃ σ ell, AdmissibleFill ψ σ ell) →
    (∀ σ ell, AdmissibleFill ψ σ ell → volume σ = 0) → Biseparable ψ
