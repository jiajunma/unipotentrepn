import CombUnipotent.LeviExtension.SectionExtendedOperator
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Each point-generator difference belongs to the fibre-relation span -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Each point-generator difference belongs to the fibre-relation span. -/
theorem section_point_generator
    (u : G → S ⊗[ℂ] End ℂ V)
    (c : S)
    (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V)
    (t : Ω)
    (i : Option (Coordinate V))
    (m : Ω ⊗[ℂ] ↥F) :
    ((sectionCoefficientAction u c d F h i).baseChange Ω m -
      totalValue x t i • m) ∈ sectionFibreRelations u c d F h x t := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  have hC :
      totalCoefficient u c d i • m =
        (sectionCoefficientAction u c d F h i).baseChange Ω m :=
    section_extended_operator u c d F h i m
  rw [← hC]
  unfold sectionFibreRelations
  apply Submodule.subset_span
  exact ⟨(i, m), rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
