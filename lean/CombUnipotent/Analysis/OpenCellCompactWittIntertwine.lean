import CombUnipotent.Analysis.OpenCellCompactWittCorrection

/-! # The added columns respect complex and quaternionic structure operators -/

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
variable (hi : ∀ i (x : U × Z), e (a i x.1,c i x.2) = b i (e x))

def opposite (c : I → Z →ₗ[ℝ] Z) (i : I) := LinearMap.adjoint (c (M.adj i))

omit [FiniteDimensional ℝ D] in
theorem opposite_pair (i : I) (z w : Z) :
    ⟪M.opposite c i z,w⟫_ℝ = ⟪z,c (M.adj i) w⟫_ℝ := LinearMap.adjoint_inner_left _ _ _

omit [FiniteDimensional ℝ D] in
theorem adjoint_left (i : I) (x y : D) :
    M.form (b i x) y = M.form x (b (M.adj i) y) := by
  rw [form,form,M.compatible,M.involution]

include hi in
theorem raw_commute (i : I) (z : Z) :
    M.raw he (M.opposite c i z) = b i (M.raw he z) := by
  apply M.raw_unique (M.raw_mem he _)
  · obtain ⟨j,hj⟩ := M.transpose (M.adj i)
    have ht : M.R (b i (M.raw he z)) = b j (M.R (M.raw he z)) := by
      apply ext_inner_right ℝ
      intro y
      rw [M.compatible,hj]
    rw [ht]
    obtain ⟨x,hx⟩ := M.raw_mem he z
    rw [← hx]
    exact ⟨_,hi j x⟩
  · intro x
    rw [M.raw_pair,M.opposite_pair,form,M.compatible,← hi]
    exact (M.raw_pair he (a (M.adj i) x.1,c (M.adj i) x.2) z).symm

include hi in
theorem shift_commute (i : I) (z : Z) :
    M.shift he (M.opposite c i z) = c i (M.shift he z) := by
  apply ext_inner_left ℝ
  intro w
  rw [M.shift_pair,M.raw_commute he hi,M.adjoint_left,← M.raw_commute he hi,
    ← M.shift_pair,M.opposite_pair,M.involution]

include hi in
theorem dual_commute (i : I) (z : Z) :
    M.dual he (M.opposite c i z) = b i (M.dual he z) := by
  rw [M.dual_eq,M.dual_eq,M.shift_commute he hi,M.raw_commute he hi,map_add,← hi]
  simp only [map_zero]

include hi in
theorem complete_commute (i : I) (x : (U × Z) × Z) :
    M.complete he ((a i x.1.1,c i x.1.2),M.opposite c i x.2) = b i (M.complete he x) := by
  rw [M.complete_eq,M.complete_eq,map_add,← hi,← M.dual_commute he hi]

end Space
end Hyperbolic
end Compact
end BMSZ.Analysis.OpenCell
