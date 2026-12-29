import CombUnipotent.Annihilator.CartanProjection
import CombUnipotent.Annihilator.InvariantForm

/-! # Dual Cartan elements and the reflection pairing -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)

theorem form_in_cartan (μ : B.Weight) :
    K.form.symm (μ.comp R.cartanProjection) ∈ B.h := by
  apply B.cartan.self_normalizing.le
  apply (B.h.mem_normalizer_iff' _).mpr
  intro x hx
  have h : (μ.comp R.cartanProjection).comp (ad ℂ D.L x) = 0 := by
    ext y
    change μ (R.cartanProjection ⁅x,y⁆) = 0
    rw [R.project_bracket (⟨x,hx⟩ : B.h),map_zero]
  rw [K.equivariant,h,map_zero,neg_zero]
  exact B.h.zero_mem

/-- The element corresponding to the extension by zero on all root spaces. -/
def dualElement : B.Weight →ₗ[ℂ] B.h where
  toFun μ := ⟨_,R.form_in_cartan K μ⟩
  map_add' x y := Subtype.ext (K.form.symm.map_add (x.comp R.cartanProjection)
    (y.comp R.cartanProjection))
  map_smul' a x := Subtype.ext (K.form.symm.map_smul a (x.comp R.cartanProjection))

theorem dualElement_form (μ : B.Weight) (x : D.L) :
    K.form (R.dualElement K μ).val x = μ (R.cartanProjection x) :=
  DFunLike.congr_fun (K.form.apply_symm_apply (μ.comp R.cartanProjection)) x

theorem dualElement_apply (μ : B.Weight) (x : B.h) :
    K.form (R.dualElement K μ).val x.val = μ x := by
  rw [R.dualElement_form,R.project_cartan]

theorem dualElement_symm (μ ν : B.Weight) :
    μ (R.dualElement K ν) = ν (R.dualElement K μ) := by
  rw [← R.dualElement_apply K μ,← R.dualElement_apply K ν,K.symm]

theorem coroot_form (a : R.positive) :
    ∃ c : ℂ, ∀ μ : B.Weight, μ (R.coroot a.val) = c * a.val (R.dualElement K μ) := by
  obtain ⟨e,f,he,_,t⟩ := R.triple a
  refine ⟨K.form e f,fun μ ↦ ?_⟩
  rw [← R.dualElement_apply K μ,← t.lie_e_f,← K.bracket,he.2 _,map_smul,
    LinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem dual_reflection (a : R.positive) (μ ν : B.Weight) :
    R.reflect a μ (R.dualElement K ν) = μ (R.dualElement K (R.reflect a ν)) := by
  obtain ⟨c,hc⟩ := R.coroot_form K a
  rw [R.dualElement_symm K μ (R.reflect a ν),R.reflect_apply,R.reflect_apply,
    LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,R.dualElement_symm K μ ν,hc μ,hc ν]
  ring

end Flag.Roots
end BMSZ.Counting.Continuation.AV
