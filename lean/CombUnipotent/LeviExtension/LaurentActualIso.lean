import CombUnipotent.LeviExtension.SectionValueQuotient
import CombUnipotent.LeviExtension.LaurentFibreRelations
import CombUnipotent.LeviExtension.SectionExtendedOperator
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.SectionCoefficientAction

/-! # The residual identities yield both the relation image and the quotient equivalence -/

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

/-- The residual identities yield both the relation image and the quotient equivalence. -/
theorem laurent_actual_iso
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
    (hk : LinearMap.ker e ≤ sectionFibreRelations u c d F h u₀ c₀)
    (hnone : ∀ x : Ω ⊗[ℂ] ↥F,
      e ((sectionCoefficientAction u c d F h none).baseChange Ω x - totalValue u₀ c₀ none • x) = 0)
    (hsome : ∀ (l : Coordinate V) (x : Ω ⊗[ℂ] ↥F),
      e ((sectionCoefficientAction u c d F h (some l)).baseChange Ω x -
        totalValue u₀ c₀ (some l) • x) =
        middleEntryValue N y (l.comp (middleLift hE)) (e x)) :
    (sectionFibreRelations u c d F h u₀ c₀).map e = middleFibreRelations N y ∧
      ∃ w : ((Ω ⊗[ℂ] ↥F) ⧸ sectionFibreRelations u c d F h u₀ c₀) ≃ₗ[Ω]
          ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y),
        ∀ x : Ω ⊗[ℂ] ↥F,
          w ((sectionFibreRelations u c d F h u₀ c₀).mkQ x) =
            (middleFibreRelations N y).mkQ (e x) := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  have hR : (sectionFibreRelations u c d F h u₀ c₀).map e =
      middleFibreRelations N y :=
    laurent_fibre_relations (hE := hE)
      u c d F h u₀ c₀ y e he hnone hsome
  have hbase : ∀ (i : Option (Coordinate V)) (x : Ω ⊗[ℂ] ↥F),
      totalCoefficient u c d i • x =
        (sectionCoefficientAction u c d F h i).baseChange Ω x := by
    intro i x
    exact section_extended_operator u c d F h i x
  have hnone' : ∀ x : Ω ⊗[ℂ] ↥F,
      e (totalCoefficient u c d none • x - totalValue u₀ c₀ none • x) = 0 := by
    intro x
    rw [hbase none x]
    exact hnone x
  have hsome' : ∀ (l : Coordinate V) (x : Ω ⊗[ℂ] ↥F),
      e (totalCoefficient u c d (some l) • x -
        totalValue u₀ c₀ (some l) • x) =
        middleEntryValue N y (l.comp (middleLift hE)) (e x) := by
    intro l x
    rw [hbase (some l) x]
    exact hsome l x
  exact ⟨hR, section_value_quotient (hE := hE) u c d F h u₀ c₀ y e he hk
    hnone' hsome'⟩

end BMSZ.Theory.LeviExtension.Effective
