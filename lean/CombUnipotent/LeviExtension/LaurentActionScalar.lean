import CombUnipotent.LeviExtension.LaurentGeometricScalar
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The algebra scalar maps agree with the orbit action on Laurent fibres -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The algebra scalar maps agree with the orbit action on Laurent fibres. -/
theorem laurent_action_scalar
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g =
      (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g))) :
    ∀ (a : orbitAlgebra s (grading hE)) (i : ℤ) (f : ↥F),
      Algebra.lsmul ℂ ℂ ↥M a (J.symm (Finsupp.single i f)) =
        J.symm (Finsupp.single i (Algebra.lsmul ℂ ℂ ↥F a f)) := by
  intro a i f
  change a • J.symm (Finsupp.single i f) =
    J.symm (Finsupp.single i (a • f))
  exact laurent_geometric_scalar hE s F M J hJ a i f

end BMSZ.Theory.LeviExtension.Effective
