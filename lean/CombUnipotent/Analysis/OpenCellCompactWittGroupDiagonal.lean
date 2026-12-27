import CombUnipotent.Analysis.OpenCellCompactWittGroupLevi

/-! # Lifting the small diagonal part of an arbitrary flag stabilizer -/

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


theorem pairing (x y) :
    W.M.form (W.frame x) (W.frame y) =
      W.M.form (W.j x.1.1) (W.j y.1.1) +
        ⟪y.2,x.1.2⟫_ℝ + W.M.sign * ⟪x.2,y.1.2⟫_ℝ := by
  change W.M.form (W.M.complete W.injective x) (W.M.complete _ y) = _
  rw [W.M.formula _ W.radical,W.plane_apply,W.plane_apply,W.M.add_right,
    W.M.add_left,W.M.add_left,W.null,W.null_left,W.null_right,add_zero,add_zero,add_zero]

def planeEnd (g) := (LinearMap.adjoint W.l.toLinearMap).comp
  ((B g).toLinearMap.comp W.l.toLinearMap)

theorem planeEnd_apply {g} (hg : g ∈ W.flag) (z) :
    W.l (W.planeEnd g z) = B g (W.l z) := by
  obtain ⟨w,hw⟩ := (show W.Stable g from hg) z
  change W.l (LinearMap.adjoint W.l.toLinearMap (B g (W.l z))) = _
  rw [hw]
  congr 1
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left]
  exact W.l.inner_map_map _ _

def oppositeEnd (g) := W.opp.comp ((B g).toLinearMap.comp W.dual)

theorem opposite_pair {g} (hg : g ∈ W.flag) (z w) :
    ⟪W.oppositeEnd g z,W.planeEnd g w⟫_ℝ = ⟪z,w⟫_ℝ := by
  have he := W.preserve g (W.l w) (W.frame ((0,0),z))
  rw [W.flag_pair,W.dual_apply,← W.planeEnd_apply hg] at he
  change ⟪W.opp (B g (W.dual z)),W.planeEnd g w⟫_ℝ = _
  obtain ⟨v,hv⟩ := W.frame.surjective (B g (W.dual z))
  rw [← hv,W.opp_apply]
  rwa [← hv,W.flag_pair] at he

def diagonal (g : H) : D →ₗ[ℝ] D :=
  let d := ((LinearMap.id : U →ₗ[ℝ] U).prodMap (W.planeEnd g)).prodMap (W.oppositeEnd g)
  W.frame.toLinearMap.comp (d.comp W.frame.symm.toLinearMap)

theorem diagonal_apply (g x) : W.diagonal g (W.frame x) =
    W.frame ((x.1.1,W.planeEnd g x.1.2),W.oppositeEnd g x.2) := by
  simp [diagonal]

theorem diagonal_preserve {g} (hg : g ∈ W.flag) (x y) :
    W.M.form (W.diagonal g x) (W.diagonal g y) = W.M.form x y := by
  obtain ⟨x,rfl⟩ := W.frame.surjective x
  obtain ⟨y,rfl⟩ := W.frame.surjective y
  rw [W.diagonal_apply,W.diagonal_apply,W.pairing,W.pairing,W.opposite_pair hg,
    W.opposite_pair hg]

theorem diagonal_op {g} (hg : g ∈ W.flag) (i x) :
    W.diagonal g (W.b i x) = W.b i (W.diagonal g x) := by
  have hL (z) : W.planeEnd g (W.c i z) = W.c i (W.planeEnd g z) := by
    apply W.l.injective
    rw [W.planeEnd_apply hg,← W.flag_op,← W.flag_op,W.planeEnd_apply hg,W.commute]
  have hO (z) : W.oppositeEnd g (W.M.opposite W.c i z) =
      W.M.opposite W.c i (W.oppositeEnd g z) := by
    change W.opp (B g (W.dual _)) = W.M.opposite W.c i (W.opp (B g (W.dual z)))
    rw [← W.dual_op,W.commute,W.opp_op]
  obtain ⟨x,rfl⟩ := W.frame.surjective x
  rw [← W.frame_ops,W.diagonal_apply,W.diagonal_apply,← W.frame_ops,hL,hO]

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
