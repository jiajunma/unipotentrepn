import CombUnipotent.LeviExtension.EntryPolynomialFibre
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.TotalFibreRelations
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.PointRelations

/-! # The section fibre quotient identifies with the polynomial point-relation model -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- The section fibre quotient identifies with the polynomial point-relation model. -/
theorem total_tensor_fibre
    (u : G → S ⊗[ℂ] X) (c d : S) (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] X) (t : Ω) :
    let ι := Option (Dual ℂ X)
    let B := target u c d
    let P := MvPolynomial (Option (Dual ℂ X)) ℂ
    let b := totalCoefficient u c d
    let z := totalValue x t
    letI : Module B ↥F := stableFunctionModule _ F h
    letI : IsScalarTower ℂ B ↥F := stable_function_tower _ F h
    let D := sectionFibreRelations u c d F h x t
    letI : Module P ↥F :=
      Module.compHom ↥F (MvPolynomial.aeval (totalCoefficient u c d)).toRingHom
    letI : Algebra P Ω :=
      (MvPolynomial.aeval (totalValue x t)).toRingHom.toAlgebra
    ∃ e : ((Ω ⊗[ℂ] ↥F) ⧸ D) ≃ₗ[Ω] (Ω ⊗[P] ↥F),
      ∀ (a : Ω) (f : ↥F), e (D.mkQ (a ⊗ₜ[ℂ] f)) = a ⊗ₜ[P] f := by
  let B := target u c d
  let P := MvPolynomial (Option (Dual ℂ X)) ℂ
  let b := totalCoefficient u c d
  let z := totalValue x t
  letI : Module B ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ B ↥F := stable_function_tower _ F h
  letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F
  letI : Module P ↥F :=
    Module.compHom ↥F (MvPolynomial.aeval b).toRingHom
  letI : Algebra P Ω :=
    (MvPolynomial.aeval z).toRingHom.toAlgebra
  exact entry_polynomial_fibre (Ω := Ω) (M := ↥F) b z

end BMSZ.Theory.LeviExtension.Effective
