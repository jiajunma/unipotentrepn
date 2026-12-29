import CombUnipotent.Annihilator.PBW

/-! # Reversal in the complex enveloping algebra -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable (L : Type) [LieRing L] [LieAlgebra ℂ L]

/-- Negate the Lie inclusion and reverse the target multiplication. -/
def negative : L →ₗ⁅ℂ⁆ (UniversalEnvelopingAlgebra ℂ L)ᵐᵒᵖ where
  toLinearMap := -((MulOpposite.opLinearEquiv ℂ).toLinearMap.comp (ι ℂ).toLinearMap)
  map_lie' {x y} := by
    change -MulOpposite.op (ι ℂ ⁅x,y⁆) = ⁅-MulOpposite.op (ι ℂ x),-MulOpposite.op (ι ℂ y)⁆
    rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket,
      MulOpposite.op_sub,MulOpposite.op_mul,MulOpposite.op_mul,neg_sub,neg_mul_neg,neg_mul_neg]

def antipode : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp (lift ℂ (negative L)).toLinearMap

theorem antipode_one : antipode L 1 = 1 :=
  congrArg MulOpposite.unop (map_one (lift ℂ (negative L)))

theorem antipode_mul (x y : UniversalEnvelopingAlgebra ℂ L) :
    antipode L (x*y) = antipode L y * antipode L x :=
  (congrArg MulOpposite.unop (map_mul (lift ℂ (negative L)) x y)).trans
    (MulOpposite.unop_mul _ _)

theorem antipode_letter (x : L) : antipode L (ι ℂ x) = -ι ℂ x :=
  congrArg MulOpposite.unop (lift_ι_apply ℂ (negative L) x)

theorem antipode_scalar (c : ℂ) :
    antipode L (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) c) =
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) c := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,antipode_one]

theorem antipode_involutive : Function.Involutive (antipode L) := by
  intro u
  have h : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : L →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ L)) := by
    rw [Counting.Continuation.AV.enveloping_generated]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    rw [antipode_letter,map_neg,antipode_letter,neg_neg]
  | algebraMap c => rw [antipode_scalar,antipode_scalar]
  | add u v _ _ hu hv => rw [map_add,map_add,hu,hv]
  | mul u v _ _ hu hv => rw [antipode_mul,antipode_mul,hu,hv]

end BMSZ.AC.IdealTransfer
