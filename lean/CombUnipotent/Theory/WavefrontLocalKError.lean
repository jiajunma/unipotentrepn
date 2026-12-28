import CombUnipotent.Theory.WavefrontLocalKBlock

/-! # Recovering the lower left block from a small operator -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

theorem skew_block_error {R : Type} [Ring R] {U A B : R} (h : U*U = U)
    (hab : A*B = 1) (he : (1-U)*A*U = (1-U)*B*U) :
    let D := (1-U)*A*U
    D*((1-B)*U) + ((1-U)*(1-A))*D = D+D := by
  let D := (1-U)*A*U
  have hd : D*B*U + (1-U)*A*D = 0 := by
    have hl : D*B*U = (1-U)*A*U*B*U := rfl
    have hr : (1-U)*A*D = (1-U)*A*((1-U)*B*U) := congrArg ((1-U)*A*·) he
    rw [hl,hr]
    simp only [mul_assoc]
    rw [← mul_add,← mul_add,← add_mul,add_sub_cancel,one_mul,← mul_assoc A,hab,one_mul,
      sub_mul,one_mul,h,sub_self]
  have hu : D*U = D := by
    unfold D
    rw [mul_assoc,h]
  have hv : (1-U)*D = D := by
    have e : (1-U)*(1-U) = 1-U := by
      rw [mul_sub,mul_one,sub_mul,one_mul,h,sub_self,sub_zero]
    unfold D
    rw [← mul_assoc,← mul_assoc,e]
  change D*((1-B)*U) + ((1-U)*(1-A))*D = D+D
  rw [sub_mul,one_mul,mul_sub,hu,← mul_assoc,mul_sub,mul_one,sub_mul,hv]
  rw [sub_add_sub_comm,hd,sub_zero]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
