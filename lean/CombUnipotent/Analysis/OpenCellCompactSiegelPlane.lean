import CombUnipotent.Analysis.OpenCellCompactSiegelBasis

/-! # The paired hyperbolic basis of the actual induction plane -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)

def planeOps (i : I) : ↥(hilbertPlane Y).range →ₗ[ℝ] ↥(hilbertPlane Y).range := (W.aux i).restrict (W.plane_stable i)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem planeOps_apply (i : I) (x : ↥(hilbertPlane Y).range) :
    (hilbertPlane Y).range.subtypeₗᵢ (W.planeOps i x) = W.aux i x := rfl

def planeDatum : Siegel.Datum I ↥(hilbertPlane Y).range :=
  CompactFlags.paired (W.ambient M hj) W.planeOps_apply

def planeBasis : (↥(hilbertPlane Y).range × ↥(hilbertPlane Y).range) ≃ₗ[ℝ] (U × D) :=
  (CompactFlags.basis (l := (hilbertPlane Y).range.subtypeₗᵢ)
    (W.ambient M hj) (W.ambient_isometry M hR hj) (hilbertPlane_dim Y hs)
    (fun x y ↦ W.plane_null M hj hd _ x.prop _ y.prop)).trans (WithLp.linearEquiv 2 ℝ _)

theorem basis_zero (x : ↥(hilbertPlane Y).range) : W.planeBasis M hR hj hd hs (x,0) = x.val.ofLp := by
  change (CompactFlags.columns (W.ambient M hj) (hilbertPlane Y).range.subtypeₗᵢ (x,0)).ofLp = _
  rw [CompactFlags.columns_apply,map_zero,map_zero,add_zero]
  rfl

theorem basis_form (x y : ↥(hilbertPlane Y).range × ↥(hilbertPlane Y).range) :
    let e := W.planeBasis M hR hj hd hs
    W.d (e x).2 (e y).2 - W.u (e x).1 (e y).1 = (W.planeDatum M hj).form x y := by
  exact (W.ambient_form M hj hd _ _).symm.trans
    (CompactFlags.columns_form (W.ambient M hj) (W.ambient_isometry M hR hj)
      (fun x y ↦ W.plane_null M hj hd _ x.prop _ y.prop) W.planeOps_apply x y)

theorem basis_extra (i : I) (x : ↥(hilbertPlane Y).range × ↥(hilbertPlane Y).range) :
    let e := W.planeBasis M hR hj hd hs
    e ((W.planeDatum M hj).extra i x) = (W.a i (e x).1,W.b i (e x).2) :=
  congrArg WithLp.ofLp (CompactFlags.columns_extra (W.ambient M hj)
    (W.ambient_isometry M hR hj) W.planeOps_apply i x)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
