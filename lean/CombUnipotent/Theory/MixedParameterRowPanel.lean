import CombUnipotent.Theory.MixedParameterLinearHaar

/-! # A rank one operation for real and quaternionic rows -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type}
  {R : Type} [DivisionRing R] [StarRing R]

def panel (w : ι → R) (a : R) : Matrix ι ι R :=
  Matrix.of fun j k ↦ star (w j) * a * w k

theorem panel_apply (w : ι → R) (a : R) (j k : ι) :
    panel w a j k = star (w j) * a * w k := rfl

theorem panel_star (w : ι → R) (a : R) : star (panel w a) = panel w (star a) := by
  ext j k
  simp only [Matrix.star_eq_conjTranspose,conjTranspose_apply,panel_apply,star_mul,
    star_star,mul_assoc]

theorem panel_add (w : ι → R) (a b : R) :
    panel w (a+b) = panel w a + panel w b := by
  ext j k
  simp only [panel_apply,mul_add,add_mul,Matrix.add_apply]

variable [Fintype ι]

def scalar (v w : ι → R) : R := ∑ j, v j * star (w j)

theorem panel_mul (w : ι → R) (a b : R) :
    panel w a * panel w b = panel w (a * scalar w w * b) := by
  ext j k
  simp only [Matrix.mul_apply,panel_apply,scalar,Finset.sum_mul,Finset.mul_sum,mul_assoc]

variable [DecidableEq ι]

def update (w : ι → R) (a : R) := 1 - panel w a

theorem row_update (v w : ι → R) (a : R) (k : ι) :
    (v ᵥ* update w a) k = v k - scalar v w * a * w k := by
  rw [update,vecMul_sub,vecMul_one,Pi.sub_apply]
  simp only [vecMul,dotProduct,panel_apply,scalar,Finset.sum_mul,mul_assoc]

theorem cancel (w : ι → R) {a b : R} (h : a * scalar w w * b = a + b) :
    update w a * update w b = 1 := by
  rw [update,update,sub_mul,one_mul,mul_sub,mul_one,panel_mul,h,panel_add]
  abel

theorem update_unitary {w : ι → R} {c : R} (h : scalar w w = c + star c) (hc : c ≠ 0) :
    update w c⁻¹ ∈ _root_.unitary (Matrix ι ι R) := by
  have e : star (update w c⁻¹) = update w (star c)⁻¹ := by
    rw [update,star_sub,star_one,panel_star,star_inv₀,update]
  have hs : star c ≠ 0 := star_ne_zero.mpr hc
  constructor
  · rw [e]
    apply cancel
    rw [h,mul_add,add_mul,mul_assoc,mul_inv_cancel₀ hc,mul_one,inv_mul_cancel₀ hs,one_mul]
  rw [e]
  apply cancel
  rw [h,mul_add,inv_mul_cancel₀ hc,add_mul,one_mul,mul_assoc,
    mul_inv_cancel₀ hs,mul_one,add_comm]

end Reduction
end BMSZ.Theory.MixedParameter.Segment
