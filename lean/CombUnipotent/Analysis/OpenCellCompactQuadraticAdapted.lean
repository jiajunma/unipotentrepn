import CombUnipotent.Analysis.SymplecticUnitary
import CombUnipotent.Analysis.OpenCellCompactQuadraticPath

/-! # The alternating form on an adapted frame of the defining space -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
open BMSZ.Analysis.Symplectic
open scoped InnerProductSpace
variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (D : Adapted C l) (hd : C.d = -1)

def phaseForm (l : ℕ) : Phase l →ₗ[ℝ] Phase l →ₗ[ℝ] ℝ :=
  (innerₗ (Phase l)).comp (turn l)

theorem phase_alt (x : Phase l) : phaseForm l x x = 0 := by
  change ⟪turn l x,x⟫_ℝ = 0
  have h := turn_skew x x
  rw [real_inner_comm (turn l x)] at h
  linarith

theorem phase_nd (x : Phase l) (h : ∀ y, phaseForm l x y = 0) : x = 0 := by
  have h₀ : ⟪turn l x,turn l x⟫_ℝ = 0 := h (turn l x)
  rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at h₀
  have := turn_sq x
  rwa [h₀,map_zero,eq_comm,neg_eq_zero] at this

include hd in
theorem phase_value (x y : Phase l) : C.B (D.vec x) (D.vec y) = (phaseForm l x y : ℂ) := by
  have he : (C.B (D.vec x) (D.vec y)).im = 0 := by
    have h := C.B_J (D.vec x) (D.vec y)
    rw [D.fixed,D.fixed] at h
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re]
    change _ = ⟪turn l x,y⟫_ℝ
    rw [D.inner,ClassicalSpace.h,D.vec_turn,map_neg,C.L_sq,hd,neg_one_smul,neg_neg,D.fixed]
  · rw [he,Complex.ofReal_im]

include hd in
theorem phase_mem (g : C.realGroup) : LinearMap.toContinuousLinearMap (D.act g) ∈ matrices (phaseForm l) := by
  intro x y
  change phaseForm l (D.act g x) (D.act g y) = phaseForm l x y
  apply Complex.ofReal_injective
  rw [← phase_value D hd,← phase_value D hd,D.act_vec,D.act_vec,g.prop.1]

def complexify (L : Phase l →L[ℝ] Phase l) : Module.End ℂ V :=
  D.e.toLinearMap.comp ((extend L.toLinearMap).comp D.e.symm.toLinearMap)

theorem complexify_vec (L : Phase l →L[ℝ] Phase l) (x : Phase l) :
    complexify D L (D.vec x) = D.vec (L x) := by
  simp only [complexify,Adapted.vec,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    D.e.symm_apply_apply,extend_inc]
  rfl
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
