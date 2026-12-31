import CombUnipotent.LeviExtension.CovariantLatticeLeft
import CombUnipotent.LeviExtension.LaurentDegreeRepresentation
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.MatrixChartParameterMap

/-! # The Laurent-degree action of ρ applied to h⁻¹ is injective -/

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

/-- The Laurent-degree action of ρ applied to h⁻¹ is injective. -/
theorem covariant_lattice_injective (ρ : H →* End ℂ N) (h : H) :
    Function.Injective (laurentDegreeAction (Poly (middle Q E)) N (ρ h⁻¹)) := by
  have hmul := covariant_lattice_left (Q := Q) (E := E) ρ h
  have hleft : ∀ y,
      laurentDegreeAction (Poly (middle Q E)) N (ρ h)
          (laurentDegreeAction (Poly (middle Q E)) N (ρ h⁻¹) y) = y := by
    intro y
    have hy := DFunLike.congr_fun hmul y
    simpa using hy
  intro y₁ y₂ hy
  rw [← hleft y₁, ← hleft y₂, hy]

end BMSZ.Theory.LeviExtension.Effective
