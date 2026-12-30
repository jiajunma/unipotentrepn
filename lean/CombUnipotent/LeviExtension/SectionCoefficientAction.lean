import CombUnipotent.LeviExtension.SectionFibreRelations

/-! # Action of a total generator on the complex section module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- Action of a total generator on the complex section module. -/
def sectionCoefficientAction (u : G → S ⊗[ℂ] X) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (i : Option (Dual ℂ X)) : End ℂ ↥F :=
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  Algebra.lsmul ℂ ℂ ↥F (totalCoefficient u c d i)

end BMSZ.Theory.LeviExtension.Effective
