import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # The same stable functions over the target algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)

/-- The same stable functions over the target algebra. -/
def stableFunctionCarrier : Submodule B (G → U) where
  carrier := (F : Set (G → U))
  zero_mem' := F.zero_mem
  add_mem' := F.add_mem
  smul_mem' b _ hx := h b _ hx

end BMSZ.Theory.LeviExtension.Effective
