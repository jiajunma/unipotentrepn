import CombUnipotent.Analysis.OpenCellCompactRadicalCoverDescend

/-! # Middle block data and the nondegenerate quotient of the flag -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Induction
namespace WittParabolic
variable {H U D Z I : Type*} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)}
namespace Coordinates
variable (W : Coordinates B U Z I)
variable {G : Type*} [Group G] {m : G →* H} {A : G →* (U →L[ℝ] U)}


def middleOp := (ContinuousLinearMap.adjoint W.j.toContinuousLinearMap).toLinearMap.comp
  (W.M.R.toLinearMap.comp W.j.toLinearMap)

theorem middleOp_apply (u) : W.j (W.middleOp u) = W.M.R (W.j u) := by
  obtain ⟨v,hv⟩ := W.middle u
  change W.j (ContinuousLinearMap.adjoint W.j.toContinuousLinearMap (W.M.R (W.j u))) = _
  rw [hv,Gram.left_inverse]

theorem middleOp_injective : Function.Injective W.middleOp := by
  intro x y e
  apply W.j.injective
  apply W.M.R.injective
  rw [← W.middleOp_apply,← W.middleOp_apply,e]

def J : U ≃L[ℝ] U :=
  (LinearEquiv.ofBijective W.middleOp ⟨W.middleOp_injective,
    LinearMap.injective_iff_surjective.mp W.middleOp_injective⟩).toContinuousLinearEquiv

theorem pair_middle (x y) :
    W.M.form (W.j x) (W.j y) = ⟪x,W.J y⟫_ℝ := by
  rw [Hyperbolic.Space.form,← W.middleOp_apply,W.j.inner_map_map,real_inner_comm]
  rfl

theorem pair_plane (x y z w) :
    W.M.form (W.j x + W.l z) (W.j y + W.l w) = W.M.form (W.j x) (W.j y) := by
  rw [W.M.add_left,W.M.add_right,W.M.add_right,W.null_left,W.null_right,W.null]
  simp

theorem dual_orth (z u) : ⟪W.dual z,W.j u⟫_ℝ = 0 := by
  obtain ⟨v,rfl⟩ := W.J.surjective u
  change ⟪_,W.j (W.middleOp v)⟫_ℝ = 0
  rw [W.middleOp_apply,real_inner_comm]
  change W.M.form (W.dual z) (W.j v) = _
  have he := W.dual_pair (v,0) z
  rw [W.plane_apply,map_zero,add_zero,inner_zero_right] at he
  rw [W.M.swap,he,mul_zero]

/-- The indicated orthogonal summand acts by the full isometry group of its
form with the same auxiliary operators, possibly through a cover. -/
structure Middle (W : Coordinates B U Z I) (A : G →* (U →L[ℝ] U)) (m : G →* H) : Prop where
  action : ∀ g x, B (m g) (W.j x) = W.j (A g x)
  split : ∀ g v, (∀ u, ⟪v,W.j u⟫_ℝ = 0) → B (m g) v = v
  full : ∀ L : U ≃ₗ[ℝ] U, (∀ i x, L (W.a i x) = W.a i (L x)) →
    (∀ x y, W.M.form (W.j (L x)) (W.j (L y)) = W.M.form (W.j x) (W.j y)) →
    ∃ g, ∀ x, A g x = L x

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
