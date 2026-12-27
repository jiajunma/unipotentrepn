import CombUnipotent.Cartans.RealMatrixRealVectors

/-! # A unit eigenvector basis with compatible partner and conjugation choices -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

def adapted (i : R.Weight) : V :=
  if i.val.re < 0 then K C (R.vector (R.partner i)) else R.vector i

theorem adapted_unit (i : R.Weight) : C.h (R.adapted i) (R.adapted i) = 1 := by
  rw [adapted]
  split
  · rw [h_K,R.vector_h,map_one]
  · exact R.vector_h i

theorem vector_ne (i : R.Weight) : R.vector i ≠ 0 := by
  intro h
  have hh := R.vector_h i
  simp [h,ClassicalSpace.h] at hh

theorem adapted_ne (i : R.Weight) : R.adapted i ≠ 0 := by
  intro h
  have hh := R.adapted_unit i
  simp [h,ClassicalSpace.h] at hh

theorem adapted_weight (i : R.Weight) : R.op (R.adapted i) = i.val • R.adapted i := by
  rw [adapted]
  split
  · have hv : R.op.HasEigenvector (R.partner i).val (R.vector (R.partner i)) :=
      ⟨mem_eigenspace_iff.mpr (R.vector_weight _),R.vector_ne _⟩
    have he := R.K_weight hv
    rw [R.partner_val,neg_neg] at he
    exact he
  · exact R.vector_weight _

theorem adapted_eigen (i : R.Weight) : R.op.HasEigenvector i.val (R.adapted i) :=
  ⟨mem_eigenspace_iff.mpr (R.adapted_weight _),R.adapted_ne _⟩

def weights : Basis R.Weight ℂ V :=
  (eigenbasis R.op R.simple R.adapted R.adapted_eigen).val

theorem weights_eq (i : R.Weight) : R.weights i = R.adapted i :=
  congrFun (eigenbasis R.op R.simple R.adapted R.adapted_eigen).property i

theorem weights_eigen (i : R.Weight) : R.op (R.weights i) = i.val • R.weights i := by
  rw [R.weights_eq,R.adapted_weight]

theorem weights_h (i k : R.Weight) :
    C.h (R.weights i) (R.weights k) = if i = k then 1 else 0 := by
  rw [R.weights_eq,R.weights_eq]
  split
  · next he => rw [he,R.adapted_unit]
  · next hn =>
      exact R.orthogonal (R.adapted_eigen i) (R.adapted_eigen k) (Subtype.val_injective.ne hn)

theorem J_weights (h : C.ε*C.d = 1) (i : R.Weight) : C.J (R.weights i) = R.weights (R.bar i) := by
  have hj (k : R.Weight) : C.J (R.vector k) = R.vector (R.bar k) := by
    rw [R.vector_J,j,h,ite_self,one_smul]
  rw [R.weights_eq,R.weights_eq,adapted,adapted,R.bar_val,Complex.conj_re]
  split
  · rw [← K_J,hj,R.commute]
  · rw [hj]

theorem K_positive (i : R.Weight) (h : 0 < i.val.re) :
    K C (R.weights i) = R.weights (R.partner i) := by
  rw [R.weights_eq,R.weights_eq,adapted,adapted,R.partner_val,Complex.neg_re,
    ite_eq_right h.not_gt,ite_eq_left (neg_neg_of_pos h),R.partner_sq]

theorem K_negative (i : R.Weight) (h : i.val.re < 0) :
    K C (R.weights i) = C.ε • R.weights (R.partner i) := by
  have hp := R.K_positive (R.partner i) (by rw [R.partner_val,Complex.neg_re]; exact neg_pos.mpr h)
  rw [R.partner_sq] at hp
  rw [← hp,K_sq]

theorem L_compact (i : R.Weight) (h : i.val.re = 0) :
    ∃ c : ℂ, C.L (R.weights i) = c • R.weights i ∧ c*c = C.d := by
  have hv : R.op.HasEigenvector i.val (R.weights i) := by rw [R.weights_eq]; exact R.adapted_eigen _
  have he := R.L_weight hv
  have hc := congrArg (fun x : R.Weight ↦ x.val) ((R.compact_weight i).mpr h)
  change conj i.val = -i.val at hc
  rw [hc,neg_neg] at he
  obtain ⟨c,hc⟩ := proportional R.simple hv he
  refine ⟨c,hc,smul_left_injective ℂ hv.2 ?_⟩
  have hh := C.L_sq (R.weights i)
  rwa [hc,map_smul,hc,smul_smul] at hh
end Element

end BMSZ.Counting.RealMatrix.Regular
