import CombUnipotent.Theory.GoodIntegralOscillatorMotionAgreement

/-! # Complexifying the comparison of opposite orientations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]
open Skew
open Complex (I)
variable {Z W : ι × ι → ℂ} {q t p : Entries ι}

def switch : (ι → ι → ℂ) →ₗ[ℂ] (ι → ι → ℂ) where
  toFun A i j := A j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def value (Z : ι × ι → ℂ) (p : Entries ι) : (ι → ι → ℂ) →ₗ[ℂ] ℂ where
  toFun A := test Z (field (delta A) p)
  map_add' A B := by rw [delta_add,field_plus,map_add]
  map_smul' c A := by rw [delta_smul,field_smul,map_smul,RingHom.id_apply]

def difference (Z W : ι × ι → ℂ) (q t p : Entries ι) :=
  value Z q - eval W p • value Z t + eval Z t • (value W p).comp switch

omit [Fintype ι] in
theorem switch_basic (i j : ι) : switch (basic i j) = basic j i := by
  funext r s
  change basic i j s r = _
  simp [basic,and_comm]

variable [DecidableEq ι]
variable (h : Agreement Z W q t p)
include h

theorem Agreement.zero {H : ι → ι → ℂ} (hu : opposite H = -H) :
    difference Z W q t p H = 0 := by
  have hb : bar H = -switch H := by
    funext i j
    exact congrFun (congrFun hu j) i
  have he : value Z q H = value Z t H * eval W p + eval Z t * value W p (bar H) :=
    h.skewHermitian hu
  rw [hb,map_neg] at he
  rw [difference,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,smul_eq_mul,he]
  ring

theorem Agreement.complex (H : ι → ι → ℂ) : difference Z W q t p H = 0 := by
  have h₁ := h.zero (H := H + (-1:ℂ) • opposite H) (by
    funext i j
    simp [opposite])
  have h₂ := h.zero (H := I • (H + opposite H)) (by
    funext i j
    simp [opposite,add_comm]
    ring)
  rw [map_smul,smul_eq_mul] at h₂
  have h₃ := (mul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero
  rw [map_add,map_smul,neg_one_smul] at h₁
  rw [map_add] at h₃
  linear_combination (h₁ + h₃) / 2

theorem Agreement.row (i j : ι) :
    eval Z (field (Skew.row i j) q) =
      eval Z (field (Skew.row i j) t) * eval W p -
      eval Z t * eval W (field (Skew.row j i) p) := by
  have he := h.complex (basic i j)
  rw [difference,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,smul_eq_mul,switch_basic] at he
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,delta_basic,test] at he
  linear_combination he

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
