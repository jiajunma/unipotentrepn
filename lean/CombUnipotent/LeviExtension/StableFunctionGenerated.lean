import CombUnipotent.LeviExtension.StableFunctionConstant

/-! # Stability for generators implies stability for every coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (F : Submodule A (G → U))

/-- Stability for generators implies stability for every coefficient. -/
theorem stable_function_generated (J : Set (G → S)) (hs : ∀ b ∈ J, ∀ x ∈ F, b • x ∈ F) (b : G → S) (hb : b ∈ Algebra.adjoin ℂ J) : ∀ x ∈ F, b • x ∈ F := by
  refine Algebra.adjoin_induction
    (motive := fun (b' : G → S) (_ : b' ∈ Algebra.adjoin ℂ J) => ∀ x ∈ F, b' • x ∈ F)
    ?_ ?_ ?_ ?_ hb
  · intro b' hb' x hx
    exact hs b' hb' x hx
  · intro z x hx
    exact stable_function_constant (F := F) (S := S) z x hx
  · intro b₁ b₂ hb₁ hb₂ ih₁ ih₂ x hx
    rw [add_smul]
    exact F.add_mem (ih₁ x hx) (ih₂ x hx)
  · intro b₁ b₂ hb₁ hb₂ ih₁ ih₂ x hx
    rw [mul_smul]
    exact ih₁ (b₂ • x) (ih₂ x hx)

end BMSZ.Theory.LeviExtension.Effective
