import CombUnipotent.AC.HomSubstitution

/-!
# Negative transpose on the complexified source of AH7

A change of signature form conjugates the negative transpose by a
linear group element. It therefore has no effect on central words.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Theory.Paper.JAMS.Family Theory.CentralTrace Module
open BMSZ.Counting.Continuation.AV

variable {n : ℕ}

def negativeTranspose (n : ℕ) : Family.linear.U n →ₐ[ℂ] Family.linear.U n :=
  unitAction _ (UnitLaw.opposite (q := @generator n) generator_bracket)

theorem negative_generator (i j : Fin n) :
    negativeTranspose n (generator i j) = -generator j i := by
  rw [negativeTranspose,unitAction_gen]

theorem negative_twice (v : Family.linear.U n) :
    negativeTranspose n (negativeTranspose n v) = v := by
  have h : (negativeTranspose n).comp (negativeTranspose n) = AlgHom.id ℂ _ := by
    apply matrix_ext
    intro i j
    rw [AlgHom.comp_apply,negative_generator,map_neg,negative_generator,neg_neg,AlgHom.id_apply]
  exact DFunLike.congr_fun h v

def negativeCenter (z : Center n) : Center n := by
  refine ⟨negativeTranspose n z.val,Subalgebra.mem_center_iff.mpr ?_⟩
  intro u
  have h := congrArg (negativeTranspose n)
    (Subalgebra.mem_center_iff.mp z.prop (negativeTranspose n u))
  rw [map_mul,map_mul,negative_twice] at h
  exact h

theorem negative_evaluation (l : Fin n → ℂ) (y : Center n) :
    charAt l (negativeCenter y) = charAt (-l) y := by
  let A := Family.linear.fullAction n (reverseBasis n)
  let F : Dual ℂ (Family.linear.U n) :=
    (topAt l).comp (A.toLinearMap.comp (negativeTranspose n).toLinearMap)
  have hf (v : Family.linear.U n) : F v = topAt l (A (negativeTranspose n v)) := rfl
  have step (u : Family.linear.U n) (i j : Fin n) :
      F (u * generator i j) = -topAt l (A (negativeTranspose n u) * generator j.rev i.rev) := by
    rw [hf,map_mul,negative_generator,map_mul,map_neg,reverse_generator,mul_neg,map_neg]
  have hu (u : Family.linear.U n) (i j : Fin n) (h : i < j) : F (u * generator i j) = 0 := by
    rw [step,top_upper _ _ (Fin.rev_lt_rev.mpr h),neg_zero]
  have hd (u : Family.linear.U n) (i : Fin n) :
      F (u * generator i i) = (((-l) ∘ Fin.revPerm) i - halfRoot n i) * F u := by
    rw [step,top_right,halfRoot_rev,hf,Function.comp_apply,Fin.revPerm_apply,Pi.neg_apply]
    ring
  have h := read_center ((-l) ∘ Fin.revPerm) F hu hd y
  have hy : (negativeCenter y).val ∈ Family.linear.invariants n :=
    (linear_invariants_eq_center n).symm ▸ (negativeCenter y).prop
  have e : A (negativeTranspose n y.val) = (negativeCenter y).val := hy (reverseBasis n)
  rw [hf,hf,e,top_center,map_one,map_one,top_one,mul_one,← charAt_permutation] at h
  exact h

/-- This agreement with the antipode holds on the center. -/
theorem contragredient_center (g : Family.linear.fullGroup n) (z : Center n) :
    Family.linear.fullAction n g (negativeTranspose n z.val) = (reverseCenter z).val := by
  have e : negativeCenter z = reverseCenter z :=
    charAt_ext _ _ fun s ↦ (negative_evaluation s z).trans (reverse_evaluation s z).symm
  have hz : (negativeCenter z).val ∈ Family.linear.invariants n :=
    (linear_invariants_eq_center n).symm ▸ (negativeCenter z).prop
  exact (hz g).trans (congrArg Subtype.val e)

end BMSZ.AC.TypeA
