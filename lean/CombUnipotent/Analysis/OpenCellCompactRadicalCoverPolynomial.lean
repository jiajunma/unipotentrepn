import CombUnipotent.Analysis.OpenCellCompactRadicalCoverLift

/-! # Polynomial square roots of unipotent matrices of index at most three -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace RadicalCover
variable {H A : Type*} [Group H] [Monoid A] {B : H →* A} {N : Subgroup H}
open scoped InnerProductSpace
variable {D I : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {b : I → D →ₗ[ℝ] D} (M : Hyperbolic.Space b)
  {X : D →ₗ[ℝ] D} (hn : ∀ u, X (X (X u)) = 0)
  (hp : ∀ x y, M.form (x + X x) (y + X y) = M.form x y)


def root (X : D →ₗ[ℝ] D) : D →ₗ[ℝ] D :=
  LinearMap.id + (1/2:ℝ) • X - (1/8:ℝ) • X.comp X

theorem root_apply (u) : root X u = u + (1/2:ℝ) • X u - (1/8:ℝ) • X (X u) := rfl

include hn in
theorem square (u : D) : root X (root X u) = u + X u := by
  simp only [root_apply,map_add,map_sub,map_smul,hn,map_zero,smul_zero]
  module

include hn in
theorem no_torsion (h : ∀ x, x + X x + X (x + X x) = x) (x : D) : X x = 0 := by
  have h₂ := h (X x)
  rw [map_add,hn,add_zero] at h₂
  have h₁ := h x
  rw [map_add] at h₁
  linear_combination (norm := module) (1/2:ℝ) • h₁ - (1/4:ℝ) • h₂

include hn hp in
theorem transpose (x y) : M.form (X x) y = M.form x (X (X y)) - M.form x (X y) := by
  let u := y - X y + X (X y)
  have hu : u + X u = y := by simp only [u,map_add,map_sub,hn]; abel
  have h := hp x u
  rw [hu,M.add_left] at h
  simp only [u,Hyperbolic.Space.form,map_add,map_sub,inner_add_left,inner_sub_left] at h
  unfold Hyperbolic.Space.form
  linarith

include hn hp in
theorem transpose_two (x y) : M.form (X (X x)) y = M.form x (X (X y)) := by
  rw [transpose M hn hp,transpose M hn hp,transpose M hn hp,hn,hn,
    M.zero_right,sub_zero,zero_sub,zero_sub,neg_neg]

include hn hp in
theorem root_preserves (x y) : M.form (root X x) (root X y) = M.form x y := by
  have e (x y) : M.form (root X x) y = M.form x y - 1/2 * M.form x (X y) +
      3/8 * M.form x (X (X y)) := by
    have he : M.form (root X x) y = M.form x y +
        1/2 * M.form (X x) y - 1/8 * M.form (X (X x)) y := by
      simp only [root_apply,Hyperbolic.Space.form,inner_sub_right,inner_add_right,
        real_inner_smul_right]
    rw [he,transpose M hn hp x,transpose_two M hn hp]
    ring
  rw [e]
  simp only [root_apply,Hyperbolic.Space.form,map_add,map_sub,map_smul,hn,map_zero,smul_zero,
    inner_add_left,inner_sub_left,real_inner_smul_left,inner_zero_left]
  ring

end RadicalCover

end Compact
end BMSZ.Analysis.OpenCell
