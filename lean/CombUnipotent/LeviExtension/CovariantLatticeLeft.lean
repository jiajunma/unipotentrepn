import CombUnipotent.LeviExtension.LaurentDegreeRepresentation
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.MatrixChartParameterMap

/-! # The two degree actions multiply to the identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi SYD BMSZ.Analysis
open ClassicalSpace ClassicalSpace.PolarOrbit BMSZ.Theory.LeviExtension.CompactBase
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial
open DualPart (momentDescent)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)

/-- The two degree actions multiply to the identity. -/
theorem covariant_lattice_left (ρ : H →* End ℂ N) (h : H) : laurentDegreeAction (Poly (middle Q E)) N (ρ h) * laurentDegreeAction (Poly (middle Q E)) N (ρ h⁻¹) = 1 := by
  calc
    laurentDegreeAction (Poly (middle Q E)) N (ρ h) *
        laurentDegreeAction (Poly (middle Q E)) N (ρ h⁻¹) =
        laurentDegreeAction (Poly (middle Q E)) N (ρ h * ρ h⁻¹) :=
      ((laurent_degree_representation (Poly (middle Q E)) N).2 (ρ h) (ρ h⁻¹)).symm
    _ = laurentDegreeAction (Poly (middle Q E)) N (ρ (h * h⁻¹)) := by
      rw [map_mul]
    _ = laurentDegreeAction (Poly (middle Q E)) N (ρ 1) := by
      rw [mul_inv_cancel h]
    _ = laurentDegreeAction (Poly (middle Q E)) N 1 := by
      rw [map_one ρ]
    _ = 1 := (laurent_degree_representation (Poly (middle Q E)) N).1

end BMSZ.Theory.LeviExtension.Effective
