-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation

open XieYounisMeiEberlyTetrahedron (entropy2)
open D5.S3.Quantum.Entanglement.EntropicFill.QuditTetrahedronGenuineRefutation
  (claim result AdmissibleFill Biseparable rho1 rho2 volume)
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

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim,
    XieYounisMeiEberlyTetrahedron.AdmissibleFill, AdmissibleFill,
    XieYounisMeiEberlyTetrahedron.Biseparable, Biseparable,
    XieYounisMeiEberlyTetrahedron.rho1, rho1,
    XieYounisMeiEberlyTetrahedron.rho2, rho2,
    XieYounisMeiEberlyTetrahedron.volume, volume,
    tetrahedron_entropy2_eq] using result
