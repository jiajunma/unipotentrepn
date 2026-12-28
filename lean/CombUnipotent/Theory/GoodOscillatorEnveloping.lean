import CombUnipotent.Theory.GoodOscillatorBracket
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The complex enveloping algebra and its principal antiautomorphism -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open scoped TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (L : Type) [LieRing L] [LieAlgebra ℝ L]

/-- Scalar extension after taking the real universal enveloping algebra. -/
abbrev Envelope := ℂ ⊗[ℝ] UniversalEnvelopingAlgebra ℝ L

def inclusion : L →ₗ⁅ℝ⁆ Envelope L :=
  (Algebra.TensorProduct.includeRight : UniversalEnvelopingAlgebra ℝ L →ₐ[ℝ] Envelope L).toLieHom.comp
    (UniversalEnvelopingAlgebra.ι ℝ)

variable {L} {B : Type} [Ring B] [Algebra ℂ B] [Algebra ℝ B] [IsScalarTower ℝ ℂ B]

def extend (f : L →ₗ⁅ℝ⁆ B) : Envelope L →ₐ[ℂ] B :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ B) (UniversalEnvelopingAlgebra.lift ℝ f)
    (fun c _ ↦ Algebra.commutes c _)

theorem extend_inclusion (f : L →ₗ⁅ℝ⁆ B) (X : L) :
    extend f (inclusion L X) = f X := by
  change extend f ((1:ℂ) ⊗ₜ[ℝ] UniversalEnvelopingAlgebra.ι ℝ X) = _
  erw [extend,Algebra.TensorProduct.lift_tmul,map_one,one_mul,UniversalEnvelopingAlgebra.lift_ι_apply]

variable (L)

def negative : L →ₗ⁅ℝ⁆ (Envelope L)ᵐᵒᵖ where
  toLinearMap := -((MulOpposite.opLinearEquiv ℝ).toLinearMap.comp (inclusion L).toLinearMap)
  map_lie' {x y} := by
    change -MulOpposite.op (inclusion L ⁅x,y⁆) =
      ⁅-MulOpposite.op (inclusion L x),-MulOpposite.op (inclusion L y)⁆
    rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket,
      MulOpposite.op_sub,MulOpposite.op_mul,MulOpposite.op_mul,neg_sub,neg_mul_neg,neg_mul_neg]

def reversal : Envelope L →ₗ[ℂ] Envelope L :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp (extend (negative L)).toLinearMap

theorem reversal_one : reversal L 1 = 1 :=
  congrArg MulOpposite.unop (map_one (extend (negative L)))

theorem reversal_mul (x y : Envelope L) : reversal L (x * y) = reversal L y * reversal L x :=
  (congrArg MulOpposite.unop (map_mul (extend (negative L)) x y)).trans
    (MulOpposite.unop_mul _ _)

theorem reversal_inclusion (X : L) : reversal L (inclusion L X) = -inclusion L X :=
  congrArg MulOpposite.unop (extend_inclusion (negative L) X)

end BMSZ.Theory.GoodOscillator
