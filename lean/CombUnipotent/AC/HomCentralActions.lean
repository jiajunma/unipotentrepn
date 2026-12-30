import CombUnipotent.AC.HomCharacter
import CombUnipotent.AC.HomFischer
import CombUnipotent.AC.TransferDiagonal

/-! # Commuting operators at the two centers of the rectangular model -/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical ComplexConjugate

open Howe Howe.JointTest Analysis.SectionTen.Moment Fock
open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic IdealTransfer
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n N : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))

def reverseCenter (z : Center n) : Center n := by
  refine ⟨antipode (Family.linear.Lie n) z.val,Subalgebra.mem_center_iff.mpr ?_⟩
  intro u
  let L := Family.linear.Lie n
  have h := congrArg (antipode L) (Subalgebra.mem_center_iff.mp z.prop (antipode L u))
  rw [antipode_mul,antipode_mul,antipode_involutive L u] at h
  exact h.symm

def differenceOp (x : Center N) (y : Center n) : End ℂ (Poly (Fin N × Fin n)) :=
  leftMap b (letters_ccr b) x.val - rightMap b (letters_ccr b) (reverseCenter y).val

theorem commute_maps (x : Family.linear.U N) (y : Family.linear.U n) :
    Commute (leftMap b (letters_ccr b) x) (rightMap b (letters_ccr b) y) :=
  congrArg Subtype.val (commute_actions b (letters_ccr b) x y).eq

theorem center_left (x : Center N) (y : Center n) (u : Family.linear.U N) :
    Commute (differenceOp b x y) (leftMap b (letters_ccr b) u) := by
  have h := congrArg (leftMap b (letters_ccr b)) (Subalgebra.mem_center_iff.mp x.prop u)
  rw [map_mul,map_mul] at h
  unfold Commute SemiconjBy differenceOp
  rw [sub_mul,mul_sub,h,(commute_maps b u (reverseCenter y).val).eq]

theorem center_right (x : Center N) (y : Center n) (u : Family.linear.U n) :
    Commute (differenceOp b x y) (rightMap b (letters_ccr b) u) := by
  have h := congrArg (rightMap b (letters_ccr b))
    (Subalgebra.mem_center_iff.mp (reverseCenter y).prop u)
  rw [map_mul,map_mul] at h
  unfold Commute SemiconjBy differenceOp
  rw [sub_mul,mul_sub,h,(commute_maps b x.val u).eq]

theorem difference_row (x : Center N) (y : Center n)
    (i j : Fin N) (p : Poly (Fin N × Fin n)) :
    differenceOp b x y (direction (rowLine i) (rowLine j) p) =
      direction (rowLine i) (rowLine j) (differenceOp b x y p) := by
  have h := LinearMap.congr_fun (center_left b x y (generator i j)).eq p
  simp only [mul_apply_eq_comp,left_direction,map_add] at h
  split at h <;> simpa only [map_smul,map_zero,add_left_inj,add_zero] using h

theorem difference_col (x : Center N) (y : Center n)
    (a c : Fin n) (p : Poly (Fin N × Fin n)) :
    differenceOp b x y (direction (colLine a) (colLine c) p) =
      direction (colLine a) (colLine c) (differenceOp b x y p) := by
  have h := LinearMap.congr_fun (center_right b x y (generator c a)).eq p
  simp only [mul_apply_eq_comp,right_direction,map_neg,neg_inj,map_add] at h
  split at h <;> simpa only [map_smul,map_zero,add_left_inj,add_zero] using h

variable {ι : Type} [Fintype ι]

def coefficient (A : Family.linear.U n →ₐ[ℂ] End ℂ (Poly ι)) (p q : Poly ι) :
    Dual ℂ (Family.linear.U n) where
  toFun u := pairing (A u p) q
  map_add' u v := by rw [map_add,LinearMap.add_apply,add_left]
  map_smul' c u := by
    rw [map_smul,LinearMap.smul_apply,smul_left]
    rfl

end BMSZ.AC.TypeA
