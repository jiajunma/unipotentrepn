import CombUnipotent.AC.HomCentralActions
import CombUnipotent.AC.HomSymmetry

/-!
# The sign in the Harish-Chandra image of the antipode

Reverse the order of the basis to put the opposite flag back in
the standard chamber. This change of basis fixes the entire center.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Theory.Paper.JAMS.Family Theory.CentralTrace Module
open BMSZ.Counting.Continuation.AV

variable {n : ℕ}

open IdealTransfer

def backwards (n : ℕ) : Mat n := Matrix.of fun i j ↦ if i.rev = j then 1 else 0

theorem backwards_mul (x : Mat n) (i j : Fin n) :
    (backwards n * x) i j = x i.rev j := by
  simp [Matrix.mul_apply,backwards,ite_mul]

theorem mul_backwards (x : Mat n) (i j : Fin n) :
    (x * backwards n) i j = x i j.rev := by
  have he (a : Fin n) : a.rev = j ↔ a = j.rev := by
    constructor
    · rintro rfl; rw [Fin.rev_rev]
    · rintro rfl; rw [Fin.rev_rev]
  simp [Matrix.mul_apply,backwards,he,mul_ite]

theorem backwards_square (n : ℕ) : backwards n * backwards n = 1 := by
  ext i j
  rw [backwards_mul]
  simp [backwards,Matrix.one_apply]

def reverseBasis (n : ℕ) : Family.linear.fullGroup n :=
  ⟨⟨backwards n,backwards n,backwards_square n,backwards_square n⟩,linear_full_group _⟩

theorem reverse_generator (i j : Fin n) :
    Family.linear.fullAction n (reverseBasis n) (generator i j) = generator i.rev j.rev := by
  rw [generator,generator,fullAction_gen]
  apply congrArg
  apply Subtype.ext
  change backwards n * Matrix.single i j (1 : ℂ) * backwards n =
    Matrix.single i.rev j.rev (1 : ℂ)
  ext a b
  have he (u v : Fin n) : v = u.rev ↔ v.rev = u := by
    constructor
    · rintro rfl; rw [Fin.rev_rev]
    · intro h; rw [← h,Fin.rev_rev]
  simp only [mul_backwards,backwards_mul,Matrix.single_apply,he a i,he b j]

theorem halfRoot_rev (i : Fin n) : halfRoot n i.rev = - halfRoot n i := by
  have he : Family.linear.twiceRho n i.rev.val = - Family.linear.twiceRho n i.val := by
    simp only [Family.twiceRho,Fin.val_rev]
    omega
  rw [halfRoot,halfRoot,he,Int.cast_neg,neg_div]

theorem reverse_evaluation (l : Fin n → ℂ) (y : Center n) :
    charAt l (reverseCenter y) = charAt (-l) y := by
  let A := Family.linear.fullAction n (reverseBasis n)
  let S := antipode (Family.linear.Lie n)
  let F : Dual ℂ (Family.linear.U n) := (topAt l).comp (A.toLinearMap.comp S)
  have hf (v : Family.linear.U n) : F v = topAt l (A (S v)) := rfl
  have step (u : Family.linear.U n) (i j : Fin n) :
      F (u * generator i j) = -topAt l (generator i.rev j.rev * A (S u)) := by
    rw [hf,antipode_mul,show S (generator i j) = -generator i j from
      antipode_letter _ (entry i j),map_mul,map_neg,reverse_generator,neg_mul,map_neg]
  have hu (u : Family.linear.U n) (i j : Fin n) (h : i < j) : F (u * generator i j) = 0 := by
    rw [step,top_lower _ _ (Fin.rev_lt_rev.mpr h),neg_zero]
  have hd (u : Family.linear.U n) (i : Fin n) :
      F (u * generator i i) = (((-l) ∘ Fin.revPerm) i - halfRoot n i) * F u := by
    rw [step,top_left,halfRoot_rev,hf,Function.comp_apply,Fin.revPerm_apply,Pi.neg_apply]
    ring
  have h := read_center ((-l) ∘ Fin.revPerm) F hu hd y
  have hy : (reverseCenter y).val ∈ Family.linear.invariants n :=
    (linear_invariants_eq_center n).symm ▸ (reverseCenter y).prop
  have e : A (S y.val) = (reverseCenter y).val := hy (reverseBasis n)
  rw [hf,hf,e,top_center,show S 1 = 1 from antipode_one _,map_one,top_one,mul_one,
    ← charAt_permutation] at h
  exact h

end BMSZ.AC.TypeA
