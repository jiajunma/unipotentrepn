import CombUnipotent.Analysis.OpenCellCompactWittDual

/-! # Correcting dual columns to an isotropic supplement -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Hyperbolic
variable {U Z D I : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup U] [Module ℝ U]
  {a : I → U →ₗ[ℝ] U} {b : I → D →ₗ[ℝ] D} {c : I → Z →ₗ[ℝ] Z}
  {e f : U × Z →ₗ[ℝ] D}
namespace Space
variable (M : Space b) (he : Function.Injective e)

def shift : Z →ₗ[ℝ] Z := (-(1:ℝ) / 2) •
  ((LinearMap.adjoint (M.R.toLinearMap.comp (M.raw he))).comp (M.raw he))

theorem shift_pair (z w : Z) : ⟪w,M.shift he z⟫_ℝ = -(M.form (M.raw he z) (M.raw he w)) / 2 := by
  simp only [shift,LinearMap.smul_apply,real_inner_smul_right,LinearMap.comp_apply,
    LinearMap.adjoint_inner_right,LinearEquiv.coe_toLinearMap,form]
  ring

def dual : Z →ₗ[ℝ] D := M.raw he + e.comp ((LinearMap.inr ℝ U Z).comp (M.shift he))

theorem dual_eq (z : Z) : M.dual he z = M.raw he z + e (0,M.shift he z) := rfl

variable (hr : ∀ z x, M.form (e (0,z)) (e x) = 0)

include hr in
theorem dual_pair (x : U × Z) (z : Z) :
    M.form (e x) (M.dual he z) = ⟪z,x.2⟫_ℝ := by
  rw [M.dual_eq,M.add_right,M.raw_pair,M.swap (e x),hr,mul_zero,add_zero]

include hr in
theorem dual_isotropic (z w : Z) : M.form (M.dual he z) (M.dual he w) = 0 := by
  rw [M.dual_eq he z,M.add_left,M.dual_pair he hr,M.shift_pair,M.dual_eq,
    M.add_right,M.swap (M.raw he z) (e _),M.raw_pair,M.shift_pair,
    M.swap (M.raw he z) (M.raw he w)]
  ring

def complete : (U × Z) × Z →ₗ[ℝ] D := e.coprod (M.dual he)

theorem complete_eq (x : (U × Z) × Z) : M.complete he x = e x.1 + M.dual he x.2 := rfl

include hr in
theorem formula (x y : (U × Z) × Z) :
    M.form (M.complete he x) (M.complete he y) =
      (M.form (e x.1) (e y.1) + ⟪y.2,x.1.2⟫_ℝ) + M.sign * ⟪x.2,y.1.2⟫_ℝ := by
  rw [M.complete_eq,M.complete_eq,M.add_left,M.add_right,M.dual_pair he hr,M.add_right,
    M.dual_isotropic he hr,add_zero,M.swap (M.dual he x.2),M.dual_pair he hr]

include hr in
theorem injective : Function.Injective (M.complete he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hs : x.2 = 0 := by
    apply ext_inner_right ℝ
    intro v
    have h := M.zero_right (e (0,v))
    rw [← hx,M.complete_eq,M.add_right,hr,M.dual_pair he hr,zero_add] at h
    exact h.trans (inner_zero_left _).symm
  rw [M.complete_eq,hs,map_zero,add_zero] at hx
  exact Prod.ext (he (hx.trans (map_zero e).symm)) hs

end Space
end Hyperbolic
end Compact
end BMSZ.Analysis.OpenCell
