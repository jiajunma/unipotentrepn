import CombUnipotent.LeviExtension.StableFunctionModule

/-! # The scalar generators preserve the original submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (F : Submodule A (G → U))

/-- The scalar generators preserve the original submodule. -/
theorem stable_function_constant (z : ℂ) (x : G → U) (hx : x ∈ F) :
    algebraMap ℂ (G → S) z • x ∈ F := by
  have h : (algebraMap ℂ (G → S) z • x : G → U) = z • x := by
    funext g
    change algebraMap ℂ S z • x g = z • x g
    exact IsScalarTower.algebraMap_smul S z (x g)
  rw [h]
  exact (F.restrictScalars ℂ).smul_mem z hx

end BMSZ.Theory.LeviExtension.Effective
