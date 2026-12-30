import CombUnipotent.LeviExtension.SectionValueQuotient
import CombUnipotent.LeviExtension.SectionCoefficientBaseChange
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The extended total coefficient action is the base-changed section coefficient action -/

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

/-- The extended total coefficient action is the base-changed section coefficient action. -/
theorem section_extended_operator
    (u : G → S ⊗[ℂ] End ℂ V)
    (c : S)
    (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F) :
    letI : Module (target u c d) ↥F := stableFunctionModule _ F h;
    letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h;
    letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F;
    ∀ i : Option (Coordinate V), ∀ x : Ω ⊗[ℂ] ↥F,
      totalCoefficient u c d i • x =
        (sectionCoefficientAction u c d F h i).baseChange Ω x := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  intro i x
  have hbc :
      (sectionCoefficientAction u c d F h i).baseChange Ω =
        actionExtension Ω (target u c d) ↥F (totalCoefficient u c d i) :=
    section_coefficient_base_change (X := End ℂ V) u c d F h i
  change actionExtension Ω (target u c d) ↥F (totalCoefficient u c d i) x =
    (sectionCoefficientAction u c d F h i).baseChange Ω x
  exact (congrArg (fun L => L x) hbc).symm

end BMSZ.Theory.LeviExtension.Effective
