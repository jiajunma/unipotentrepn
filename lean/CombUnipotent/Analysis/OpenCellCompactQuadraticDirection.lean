import CombUnipotent.Analysis.OpenCellCompactQuadraticTransvection

/-! # A direction perpendicular to the old fixed space -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
  (ha : ∀ x, F x x = 0) (hn : ∀ x, (∀ y, F x y = 0) → x = 0)

include hn in
theorem onto {A : W →L[ℝ] W} (h : A ∈ matrices F) : Function.Surjective A := by
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hn
    intro y
    change A x = 0 at hx
    rw [← h x y,hx,map_zero,LinearMap.zero_apply]
  exact LinearMap.injective_iff_surjective.mp hi

include ha hn in
theorem direction {A : W →L[ℝ] W} (h : A ∈ matrices F) {x : W} (hx : A x ≠ x) :
    ∃ v, (∀ y, A y = y → F v y = 0) ∧ F v (A x) ≠ 0 ∧ F x v ≠ 0 := by
  obtain ⟨y,hy⟩ : ∃ y, F (A x - x) y ≠ 0 := by
    by_contra! hf
    exact hx (sub_eq_zero.mp (hn _ hf))
  let v := A y - y
  have hv (z) (hz : A z = z) : F v z = 0 := by
    unfold v
    rw [map_sub,LinearMap.sub_apply,← hz, h,hz,sub_self]
  have h₁ : F v (A x) ≠ 0 := by
    unfold v
    rw [map_sub,LinearMap.sub_apply,h,skew F ha y x,skew F ha y (A x)]
    rw [map_sub,LinearMap.sub_apply] at hy
    exact (show -F x y - -F (A x) y = F (A x) y - F x y by ring).symm ▸ hy
  by_cases h₂ : F x v = 0
  · obtain ⟨w,hw⟩ := onto F hn h v
    have hw₀ (z) (hz : A z = z) : F w z = 0 := by
      rw [← h w z,hw,hz,hv z hz]
    have h₃ : F x w ≠ 0 := by
      rw [skew F ha x w,neg_ne_zero,← h w x,hw]
      exact h₁
    by_cases h₄ : F w (A x) = 0
    · refine ⟨v+w,fun z hz ↦ ?_,?_,?_⟩
      · rw [map_add,LinearMap.add_apply,hv z hz,hw₀ z hz,zero_add]
      · rwa [map_add,LinearMap.add_apply,h₄,add_zero]
      · rwa [map_add,h₂,zero_add]
    · exact ⟨w,hw₀,h₄,h₃⟩
  · exact ⟨v,hv,h₁,h₂⟩
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
