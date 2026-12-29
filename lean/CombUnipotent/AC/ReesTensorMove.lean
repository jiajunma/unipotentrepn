import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Compact action on each polynomial coefficient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical

variable {k P : Type} [Field k] [CommRing P] [Algebra k P]
    {E : Type} [AddCommGroup E] [Module k E]

theorem tensor_move {I : Type} (b : Basis I k P)
    (g : End k E)
    (x : P ⊗[k] E)
    (i : I) :
  equivFinsuppOfBasisLeft b (g.lTensor P x) i = g (equivFinsuppOfBasisLeft b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p e =>
      simp [LinearMap.lTensor_tmul, equivFinsuppOfBasisLeft_apply_tmul_apply]
  | add x y hx hy =>
      simp [map_add, hx, hy, Finsupp.add_apply]

end BMSZ.AC.Rees
