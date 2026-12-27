import CombUnipotent.Analysis.CompactVacuumDeck

/-! # The squared vacuum character and the orthogonal splitting factor -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open LinearMap Module

def full (a : C.realGroup) := LinearMap.det a.val.toLinearMap

@[simp] theorem full_one (C : ClassicalSpace V) : full (1:C.realGroup) = 1 :=
  map_one LinearMap.det

theorem full_inv (a : C.realGroup) : full a⁻¹ * full a = 1 := by
  unfold full
  rw [← map_mul]
  have h : (a⁻¹).val.toLinearMap * a.val.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ a.val.symm_apply_apply x
  rw [h,map_one]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem full_split (a : C.realGroup) (ha : a.val ∈ C.compactGroup) :
    full a = LinearMap.det (positive C a) * LinearMap.det (negative C a) := by
  have hp : P C ∈ Module.End.invtSubmodule a.val.toLinearMap := fun x hx ↦ (posK a ha ⟨x,hx⟩).property
  have hn : N C ∈ Module.End.invtSubmodule a.val.toLinearMap := fun x hx ↦ (negK a ha ⟨x,hx⟩).property
  rw [← posK_det a ha,← negK_det a ha]
  exact det_eq_det_restrict_mul_of_isCompl C.grading_isCompl hp hn

theorem full_square (a : C.realGroup) : full a * full a = 1 := by
  let b := Module.finBasis ℂ V
  let u := a.val.toLinearMap
  have he : C.B.comp u u = C.B := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ a.property.1 x y
  have h := congrArg Matrix.det (BilinForm.toMatrix_comp b b C.B u u)
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,det_toMatrix] at h
  apply mul_right_cancel₀ ((BilinForm.nondegenerate_iff_det_ne_zero b).mp C.nondegenerate)
  rw [one_mul,mul_right_comm]
  exact h.symm

theorem full_active (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (hd : C.d = -1) :
    full a = 1 := (full_split a ha).trans (complementary_det C hd a ha)

/-- Fock half determinant squared, including the determinant correction on
the disconnected orthogonal factor for the ordinary orthogonal splitting. -/
def squareValue (d : C.IsHoweDual D) (a : C.realGroup) (b : D.realGroup)
    (ha : a.val ∈ C.compactGroup) (hb : b.val ∈ D.compactGroup) : ℂ :=
  LinearMap.det (inverse d a b ha hb) * full a ^ D.gradingSignature.1 * full b ^ C.gradingSignature.1

variable (d : C.IsHoweDual D) (a : C.realGroup) (b : D.realGroup)
  (ha : a.val ∈ C.compactGroup) (hb : b.val ∈ D.compactGroup)

theorem square_product :
    squareValue d a b ha hb =
      squareValue d a 1 ha D.compactGroup.one_mem * squareValue d 1 b C.compactGroup.one_mem hb := by
  have ec : negative C 1 = 1 := LinearMap.ext (plus_add_minus C)
  have ed : negative D 1 = 1 := LinearMap.ext (plus_add_minus D)
  simp only [squareValue,inverse_det,inv_one,full_one,CompactLine.positive_one,ec,ed,map_one,
    one_pow,mul_one,one_mul]
  ring

theorem square_left_active (hd : C.d = -1) :
    squareValue d a 1 ha D.compactGroup.one_mem =
      LinearMap.det (positive C a) ^ ((D.gradingSignature.2:ℤ) - D.gradingSignature.1) := by
  rw [squareValue,inv_left d a ha hd,full_one,full_active a ha hd,one_pow,one_pow,mul_one,mul_one]

theorem square_right_active (hd : D.d = -1) :
    squareValue d 1 b C.compactGroup.one_mem hb =
      LinearMap.det (positive D b) ^ ((C.gradingSignature.1:ℤ) - C.gradingSignature.2) := by
  rw [squareValue,inv_right d b hb hd,full_one,full_active b hb hd,one_pow,one_pow,mul_one,mul_one]

theorem square_left_inactive (hd : C.d = 1) :
    squareValue d a 1 ha D.compactGroup.one_mem = 1 := by
  have ed : negative D 1 = 1 := LinearMap.ext (plus_add_minus D)
  have he := D.gradingSignature_eq_of_d_neg (by rw [d.d_eq,hd])
  rw [squareValue,inverse_det,inv_one,ed,CompactLine.positive_one,full_one,map_one,
    one_pow,one_pow,mul_one,mul_one,mul_one,he,← mul_pow,← full_split a ha,
    ← mul_pow,full_square,one_pow]

theorem square_right_inactive (hd : D.d = 1) :
    squareValue d 1 b C.compactGroup.one_mem hb = 1 := by
  have ec : negative C 1 = 1 := LinearMap.ext (plus_add_minus C)
  have he := C.gradingSignature_eq_of_d_neg (by rw [d.symm.d_eq,hd])
  rw [squareValue,inverse_det,ec,CompactLine.positive_one,full_one,map_one,
    one_pow,one_pow,one_mul,one_mul,mul_one,he,← mul_pow,mul_comm (LinearMap.det (negative D b⁻¹)),
    ← full_split b⁻¹ (compact_inv b hb),← mul_pow,full_inv,one_pow]

end Fock
end BMSZ.Analysis.Symplectic.Two
