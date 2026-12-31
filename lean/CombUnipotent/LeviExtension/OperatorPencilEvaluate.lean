import CombUnipotent.LeviExtension.OperatorPencilCharacter
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Specialize the operator pencil to the two evaluation characters -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G H U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {C : Subalgebra ℂ (H → ℂ)}
    (T : G → U →ₗ[ℂ] U) (S : H → W →ₗ[ℂ] W) (j : W →ₗ[ℂ] U) (a : U) (v : W)

/-- Specialize the operator pencil to the two evaluation characters. -/
theorem operator_pencil_evaluate (g : G) (h : H)
    (hT : ∀ u : U, (fun k : G ↦ T k u) ∈ regular A U)
    (hv : (fun k : H ↦ S k v) ∈ regular C W) (z : ℂ) :
    regularOperator (regularPointMap ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val) U) T
        (z • ((1 : ℂ) ⊗ₜ[ℂ] a) +
          j.lTensor ℂ
            (regularOperator
              (regularPointMap ((Pi.evalAlgHom ℂ (fun _ : H ↦ ℂ) h).comp C.val) W) S
              ((1 : ℂ) ⊗ₜ[ℂ] v))) =
      (1 : ℂ) ⊗ₜ[ℂ] T g (z • a + j (S h v)) := by
  exact operator_pencil_character (T := T) (S := S) (j := j) (a := a) (v := v)
    g h
    ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val)
    ((Pi.evalAlgHom ℂ (fun _ : H ↦ ℂ) h).comp C.val)
    (fun f => rfl) (fun f => rfl) hT hv z

end BMSZ.Theory.LeviExtension.CompactBase
