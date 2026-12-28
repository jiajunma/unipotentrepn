import CombUnipotent.Theory.SiegelEigenlineProjection

/-! # Removing one negative eigenline with a reflection -/

noncomputable section

namespace BMSZ.Theory.SiegelEigenline
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

def reflection (v : Fin m → ℂ) : Mat m := 1 - (2:ℂ) • projector v

theorem involutive (v : Fin m → ℂ) : reflection v * reflection v = 1 := by
  rw [reflection,sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,smul_mul_assoc,
    mul_smul_comm,square]
  simp only [two_smul]
  abel

theorem adjoint (v : Fin m → ℂ) : (reflection v)ᴴ = reflection v := by
  rw [reflection,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,self]
  simp

theorem det_reflection (hv : v ≠ 0) : (reflection v).det = -1 := by
  rw [reflection,sub_eq_add_neg,← neg_smul,det hv]
  norm_num

theorem reflected (hv : v ≠ 0) : reflection v *ᵥ v = -v := by
  rw [reflection,sub_mulVec,one_mulVec,smul_mulVec,fixes hv,two_smul]
  abel

theorem remains (h : star v ⬝ᵥ w = 0) : reflection v *ᵥ w = w := by
  rw [reflection,sub_mulVec,one_mulVec,smul_mulVec,kills h,smul_zero,sub_zero]

theorem second (h : Yᴴ * Y = 1) (hd : Y.det = 1) (hv : v ≠ 0) (he : Y *ᵥ v = -v) :
    ∃ (w : Fin m → ℂ) (z : ℂ), w ≠ 0 ∧ z ≠ 1 ∧ Y *ᵥ w = z • w ∧ star v ⬝ᵥ w = 0 := by
  let Z := Y * reflection v
  have hu : Zᴴ * Z = 1 := by
    unfold Z
    rw [conjTranspose_mul,adjoint,mul_assoc,← mul_assoc Yᴴ Y,h,one_mul,involutive]
  have hn : Z ≠ 1 := by
    intro hh
    have hd' := congrArg Matrix.det hh
    rw [show Z = Y * reflection v from rfl,Matrix.det_mul,hd,det_reflection hv,Matrix.det_one] at hd'
    norm_num at hd'
  have hx : Z *ᵥ v = v := by
    unfold Z
    rw [← mulVec_mulVec,reflected hv,mulVec_neg,he,neg_neg]
  obtain ⟨w,z,hw,hz,hy⟩ := line hu hn
  have ho := orthogonal hu hx hy hz
  unfold Z at hy
  rw [← mulVec_mulVec,remains ho] at hy
  exact ⟨w,z,hw,hz,hy,ho⟩

end BMSZ.Theory.SiegelEigenline
