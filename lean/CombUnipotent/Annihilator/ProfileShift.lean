import CombUnipotent.Annihilator.Blocks
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # The group algebra acts by translations on formal weight profiles -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} (Q : R.Lattice)

def translations : Multiplicative Q.Q →* Module.End ℂ (B.Weight → ℂ) where
  toFun a :=
    { toFun := fun g μ ↦ g (μ-a.toAdd.val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext
    intro g
    funext μ
    change g (μ-0) = g μ
    rw [sub_zero]
  map_mul' a b := by
    apply LinearMap.ext
    intro g
    funext μ
    change g (μ-(a.toAdd.val+b.toAdd.val)) = g (μ-a.toAdd.val-b.toAdd.val)
    rw [sub_add_eq_sub_sub]

def shifts : AddMonoidAlgebra ℂ Q.Q →ₐ[ℂ] Module.End ℂ (B.Weight → ℂ) :=
  AddMonoidAlgebra.lift ℂ _ _ (translations Q)

theorem shifts_single (β : Q.Q) (g : B.Weight → ℂ) (μ : B.Weight) :
    shifts Q (AddMonoidAlgebra.single β 1) g μ = g (μ-β.val) := by
  rw [shifts,AddMonoidAlgebra.lift_single,one_smul]
  rfl

theorem shifts_sum (s : Multiset Q.Q) (g : B.Weight → ℂ) (μ : B.Weight) :
    shifts Q ((s.map fun β ↦ AddMonoidAlgebra.single β (1 : ℂ)).sum) g μ =
      (s.map fun β ↦ g (μ-β.val)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      map_add,LinearMap.add_apply,Pi.add_apply,shifts_single,ih]

end BMSZ.Counting.Continuation.AV.Flag.Roots
