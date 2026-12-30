import CombUnipotent.LeviExtension.StableResidualSurjective
import CombUnipotent.LeviExtension.WittLeftInverse
import CombUnipotent.LeviExtension.SectionExtendedOperator
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.MiddleEntryValue

/-! # The fibre relation span maps onto the middle fibre relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {s : Cover G Q}
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {A : Subalgebra ℂ (G → ℂ)}

/-- The fibre relation span maps onto the middle fibre relations. -/
theorem laurent_fibre_relations
    (u : G → S ⊗[ℂ] End ℂ V)
    (c : S)
    (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (u₀ : Ω ⊗[ℂ] End ℂ V)
    (c₀ : Ω)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (e : (Ω ⊗[ℂ] ↥F) →ₗ[Ω] (Ω ⊗[ℂ] N))
    (he : Function.Surjective e)
    (hnoneC : ∀ x : Ω ⊗[ℂ] ↥F,
      e ((sectionCoefficientAction u c d F h none).baseChange Ω x -
        totalValue u₀ c₀ none • x) = 0)
    (hsomeC : ∀ (l : Coordinate V) (x : Ω ⊗[ℂ] ↥F),
      e ((sectionCoefficientAction u c d F h (some l)).baseChange Ω x -
        totalValue u₀ c₀ (some l) • x) =
        middleEntryValue N y (l.comp (middleLift hE)) (e x)) :
    (sectionFibreRelations u c d F h u₀ c₀).map e = middleFibreRelations N y := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) :=
    actionExtensionModule Ω _ ↥F
  have hf : Function.Surjective (fun l : Coordinate V ↦ l.comp (middleLift hE)) :=
    witt_left_inverse hE
  have hnone : ∀ x : Ω ⊗[ℂ] ↥F,
      e (totalCoefficient u c d none • x - totalValue u₀ c₀ none • x) = 0 := by
    intro x
    rw [section_extended_operator u c d F h none x]
    exact hnoneC x
  have hsome : ∀ (l : Coordinate V) (x : Ω ⊗[ℂ] ↥F),
      e (totalCoefficient u c d (some l) • x -
        totalValue u₀ c₀ (some l) • x) =
        middleEntryValue N y (l.comp (middleLift hE)) (e x) := by
    intro l x
    rw [section_extended_operator u c d F h (some l) x]
    exact hsomeC l x
  have hres := stable_residual_surjective u c d u₀ c₀
    (Ω ⊗[ℂ] ↥F) (Ω ⊗[ℂ] N) _ e
    (fun l : Coordinate V ↦ l.comp (middleLift hE))
    (fun j z ↦ middleEntryValue N y j z) he hf hnone hsome
  simpa only [sectionFibreRelations, totalFibreRelations, middleFibreRelations] using hres

end BMSZ.Theory.LeviExtension.Effective
