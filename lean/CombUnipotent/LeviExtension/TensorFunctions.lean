import CombUnipotent.LeviExtension.EffectiveAmbient
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Regular tensors as vector-valued functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluate the scalar coefficient at each point, leaving the
vector factor unchanged. -/
def tensorFunctions (A : Subalgebra ℂ (G → ℂ)) (U : Type) [AddCommGroup U] [Module ℂ U] :
    A ⊗[ℂ] U →ₗ[ℂ] (G → U) :=
  LinearMap.pi fun g ↦
    (TensorProduct.lid ℂ U).toLinearMap.comp
      (((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val).toLinearMap.rTensor U)

end BMSZ.Theory.LeviExtension.CompactBase
