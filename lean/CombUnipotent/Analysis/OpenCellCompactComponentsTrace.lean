import CombUnipotent.Analysis.OpenCellCompactComponentsDirection

/-! # The derivative of the first-block trace detects all off-diagonal entries -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Component
open ContinuousLinearMap
variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
local notation "Mat" => (U × D) →L[ℝ] (U × D)

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ D]

def score : Mat →L[ℝ] ℝ :=
  let e := stdOrthonormalBasis ℝ U
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Mat) (F' := ℝ) {
    toFun := fun g ↦ ∑ i, ⟪(g (e i,0)).1,e i⟫_ℝ
    map_add' := by
      intro g h
      simp only [add_apply,Prod.fst_add,inner_add_left,Finset.sum_add_distrib]
    map_smul' := by
      intro r g
      simp only [smul_apply,Prod.smul_fst,real_inner_smul_left,RingHom.id_apply,
        smul_eq_mul,Finset.mul_sum] }

open Diagonal.Forms

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem adjoint (g h : Mat) (hg : ∀ x y, euclidean U D (g x) (g y) = euclidean U D x y)
    (hi : ∀ x, g (h x) = x) (u : U) (v : D) :
    ⟪(g (0,v)).1,u⟫_ℝ = ⟪v,(h (u,0)).2⟫_ℝ := by
  have he := hg (0,v) (h (u,0))
  rw [hi] at he
  change ⟪(g (0,v)).1,u⟫_ℝ + ⟪(g (0,v)).2,(0:D)⟫_ℝ =
    ⟪(0:U),(h (u,0)).1⟫_ℝ + ⟪v,(h (u,0)).2⟫_ℝ at he
  simpa using he

theorem vanishing (g h : Mat) (hg : ∀ x y, euclidean U D (g x) (g y) = euclidean U D x y)
    (hi : ∀ x, g (h x) = x) (hz : score (g * variation g h) = 0) (v : D) :
    (g (0,v)).1 = 0 := by
  let e := stdOrthonormalBasis ℝ U
  have he (u : U) : ⟪((g * variation g h) (u,0)).1,u⟫_ℝ = -‖(h (u,0)).2‖ ^ 2 := by
    rw [mul_def,comp_apply,apply,show g (0,(u,(0:D)).2) = 0 from map_zero g,Prod.fst_zero,
      adjoint g h hg hi,
      inner_neg_left,real_inner_self_eq_norm_sq]
  change ∑ i, ⟪((g * variation g h) (e i,0)).1,e i⟫_ℝ = 0 at hz
  simp only [he,Finset.sum_neg_distrib,neg_eq_zero] at hz
  have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hz
  apply e.repr.injective
  ext i
  have hy : (h (e i,0)).2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hu i (Finset.mem_univ _)))
  rw [e.repr_apply_apply,map_zero,real_inner_comm,adjoint g h hg hi,hy,inner_zero_right]
  rfl

end Component
end Compact
end BMSZ.Analysis.OpenCell
