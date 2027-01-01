import CombUnipotent.LeviExtension.ChartLayerBases
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.UniformColumns
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.Orbit.Eigenflag.CharacterFibre
import CombUnipotent.LeviExtension.SlicePrincipalChoice

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 430000
variable {ξ : Kind} {xs : DualPart} {j : ℕ} {E : Submodule ℂ V}
    {T : End ℂ V}

/-- Every nonempty signed stratum has a prime of equations on a principal open. -/
theorem slice_family_prime
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (ys : DualPart) (D : ILS)
    [Nonempty (signedFamily C ys D)] :
    ∃ (J : Ideal (MvPolynomial ι ℂ)) (s : MvPolynomial ι ℂ), J.IsPrime ∧ (∃ u : signedFamily C ys D, (signedValue (ys := ys) (D := D) b) u s ≠ 0) ∧ J = principalEquations (signedValue (ys := ys) (D := D) b) s := by
  classical
  exact slice_principal_choice (signedValue (ys := ys) (D := D) b)

end BMSZ.Theory.LeviExtension.Effective
