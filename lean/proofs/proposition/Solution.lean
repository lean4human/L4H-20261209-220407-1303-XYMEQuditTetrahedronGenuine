-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation

open XieYounisMeiEberlyTetrahedron (entropy2 rho1 rho2)
open D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation
  (result AdmissibleFill volume)
open D5.S3.Quantum.Information.ChenKatoBrandaoCMIRefutation (entropy)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (spectralEntropy)

private theorem tetrahedron_entropy2_eq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) :
    entropy2 ρ = D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation.entropy2 ρ := by
  by_cases h : ρ.IsHermitian
  · simp only [entropy2, D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation.entropy2,
      entropy, dif_pos h, spectralEntropy]
  · simp only [entropy2, D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation.entropy2,
      entropy, dif_neg h]

private theorem tetrahedron_admissibleFill_iff {d : ℕ} (ψ : (Fin 4 → Fin d) → ℂ)
    (σ : Fin 6 → ℝ) (ell : ℝ) :
    XieYounisMeiEberlyTetrahedron.AdmissibleFill ψ σ ell ↔ AdmissibleFill ψ σ ell := by
  unfold XieYounisMeiEberlyTetrahedron.AdmissibleFill AdmissibleFill
  rw [tetrahedron_entropy2_eq (rho1 ψ 0), tetrahedron_entropy2_eq (rho1 ψ 1),
    tetrahedron_entropy2_eq (rho1 ψ 2), tetrahedron_entropy2_eq (rho1 ψ 3),
    tetrahedron_entropy2_eq (rho2 ψ 0 1), tetrahedron_entropy2_eq (rho2 ψ 0 2),
    tetrahedron_entropy2_eq (rho2 ψ 0 3)] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply result
  intro d hd ψ hnorm hExists hAllZero
  have hTargetExists : ∃ σ ell, XieYounisMeiEberlyTetrahedron.AdmissibleFill ψ σ ell := by
    obtain ⟨σ, ell, hFill⟩ := hExists
    exact ⟨σ, ell, (tetrahedron_admissibleFill_iff ψ σ ell).mpr hFill⟩
  have hTargetAllZero (σ : Fin 6 → ℝ) (ell : ℝ)
      (hFill : XieYounisMeiEberlyTetrahedron.AdmissibleFill ψ σ ell) :
      XieYounisMeiEberlyTetrahedron.volume σ = 0 := by
    change volume σ = 0
    exact hAllZero σ ell ((tetrahedron_admissibleFill_iff ψ σ ell).mp hFill)
  change XieYounisMeiEberlyTetrahedron.Biseparable ψ
  exact hTarget d hd ψ hnorm hTargetExists hTargetAllZero
