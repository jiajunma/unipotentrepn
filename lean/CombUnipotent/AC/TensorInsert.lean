import CombUnipotent.AC.TensorRight

/-! # Inserting the unit of the incoming quotient -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {W : Type} [Ring W] [Algebra ℂ W]
  {L : Type} [LieRing L] [LieAlgebra ℂ L] {B : Type} [Ring B] [Algebra ℂ B]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  (π : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] B)
  (J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))
  (ker : ∀ u, u ∈ J ↔ π u = 0) (onto : Function.Surjective π)

include ker in
theorem tensor_kills (w : W) (hw : w ∈ incoming ρ J) (b : B) : tensorClass ρ π w b = 0 := by
  have h := incoming_zero ρ (Algebra.lsmul ℂ ℂ W) ((Algebra.lsmul ℂ ℂ B).comp π)
    (tensorClass ρ π) J (fun u hu y ↦ by
      change π u * y = 0
      rw [(ker u).mp hu,zero_mul]) (tensor_diagonal ρ π) hw 1 b
  change tensorClass ρ π (w*1) b = 0 at h
  rwa [mul_one] at h

def insertUnit (ker : ∀ u, u ∈ J ↔ π u = 0) :
    RightSpace (incoming ρ J) →ₗ[ℂ] TensorSpace ρ π :=
  ((incoming ρ J).restrictScalars ℂ).liftQ ((tensorClass ρ π).flip 1)
    fun w hw ↦ tensor_kills ρ π J ker w hw 1

theorem insert_apply (w : W) :
    insertUnit ρ π J ker (project (incoming ρ J) w) = tensorClass ρ π w 1 := rfl

theorem tensor_reduce (u : UniversalEnvelopingAlgebra ℂ L) (w : W) :
    insertUnit ρ π J ker (project (incoming ρ J) (ρ (antipode L u)*w)) =
      tensorClass ρ π w (π u) := by
  rw [insert_apply,tensor_word,mul_one]

end BMSZ.AC.IdealTransfer
