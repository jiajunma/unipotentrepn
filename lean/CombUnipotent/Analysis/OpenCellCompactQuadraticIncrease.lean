import CombUnipotent.Analysis.OpenCellCompactQuadraticDirection

/-! # At most two transvections strictly enlarge the fixed space -/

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

theorem fixes {A : W →L[ℝ] W} {v : W} (hv : ∀ y, A y = y → F v y = 0)
    (c : ℝ) : fixed A ≤ fixed (transvection F v c * A) := by
  intro y hy
  change A y = y at hy
  change transvection F v c (A y) = y
  rw [hy,transvection_apply,hv _ hy,zero_smul,smul_zero,add_zero]

include ha in
theorem increase_direct {A : W →L[ℝ] W} (h : A ∈ matrices F) {x : W} (hx : F x (A x) ≠ 0) :
    ∃ B ∈ matrices F, fixed A ≤ fixed B ∧ B x = x ∧ JoinedIn (matrices F) A B := by
  let v := x - A x
  let c := (F x (A x))⁻¹
  have hv (y) (hy : A y = y) : F v y = 0 := by
    unfold v
    rw [map_sub,LinearMap.sub_apply,← hy,h,hy,sub_self]
  refine ⟨_,step_mem F ha h v c,fixes F hv c,?_,step_joined F ha h v c⟩
  change transvection F v c (A x) = x
  rw [transvection_apply,smul_smul]
  unfold c v
  rw [map_sub,LinearMap.sub_apply,ha,sub_zero,inv_mul_cancel₀ hx,one_smul,add_sub_cancel]

include ha hn in
theorem increase {A : W →L[ℝ] W} (h : A ∈ matrices F) {x : W} (hx : A x ≠ x) :
    ∃ B ∈ matrices F, fixed A < fixed B ∧ JoinedIn (matrices F) A B := by
  obtain ⟨B,hB,hAB,hxB,hj⟩ :
      ∃ B ∈ matrices F, fixed A ≤ fixed B ∧ B x = x ∧ JoinedIn (matrices F) A B := by
    by_cases he : F x (A x) = 0
    · obtain ⟨v,hv,h₁,h₂⟩ := direction F ha hn h hx
      let C := transvection F v 1 * A
      have hc : F x (C x) ≠ 0 := by
        change F x (transvection F v 1 (A x)) ≠ 0
        rw [transvection_apply,one_smul,map_add,map_smul,he,zero_add,smul_eq_mul]
        exact mul_ne_zero h₁ h₂
      obtain ⟨B,hB,hCB,hxB,hj⟩ := increase_direct F ha (step_mem F ha h v 1) hc
      exact ⟨B,hB,(fixes F hv 1).trans hCB,hxB,(step_joined F ha h v 1).trans hj⟩
    · exact increase_direct F ha h he
  exact ⟨B,hB,lt_of_le_not_ge hAB (fun hBA ↦ hx (hBA (show x ∈ fixed B from hxB))),hj⟩
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
