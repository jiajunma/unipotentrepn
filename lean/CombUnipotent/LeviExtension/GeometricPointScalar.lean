import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.CovariantModule

/-! # Geometric evaluation takes multiplication by a function of the split grading to its character value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Geometric evaluation takes multiplication by a function of the split grading to its character value. -/
theorem geometric_point_scalar (hl : H ≤ levi s E) (D : H → End ℂ U)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (b : orbitAlgebra s (grading hE))
    (x : covariantModule hE hl D) :
    regularPointMap χ U (b • x).val =
      χ ⟨b.val, matrix_regular (orbit_regular s (grading hE) b.prop)⟩ •
        regularPointMap χ U x.val := by
  exact regular_point_scalar χ
    ⟨b.val, matrix_regular (orbit_regular s (grading hE) b.prop)⟩ x.prop.1

end BMSZ.Theory.LeviExtension.CompactBase
