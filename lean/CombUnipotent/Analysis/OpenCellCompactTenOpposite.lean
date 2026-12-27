import CombUnipotent.Analysis.OpenCellCompactTenQuaternionic

/-! # The two determinant conventions on the Siegel Levi -/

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
variable {K : Type*} [Group K] {i : K →* J}
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley OneParam
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

def opposite (p : P) : (W.planeDatum M hj).levi :=
  ⟨adjoint (W.block M hj R p⁻¹).val,(W.planeDatum M hj).stable _ (W.block M hj R p⁻¹).prop⟩

theorem opposite_low [TopologicalSpace J] (hI : W.Image i b) (ht : IsProperMap T)
    (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z) (p : P) :
    (W.opposite M hj R p).val = (W.siegel M hR hj hd hs R hI ht).low p := by
  rw [Siegel.Datum.Parabolic.low_eq]
  let L := W.siegel M hR hj hd hs R hI ht
  change _ = adjoint (L.A p⁻¹).val
  rw [show L.A p⁻¹ = _ from W.siegel_block M hR hj hd hs R hI ht _]
  rfl

theorem opposite_det (p : P) :
    (W.opposite M hj R p).val.det = ((W.block M hj R p).val.det)⁻¹ := by
  let e := stdOrthonormalBasis ℝ ↥(hilbertPlane Y).range
  change (adjoint (restriction R p⁻¹)).det = ((restriction R p).det)⁻¹
  have he : (adjoint (restriction R p⁻¹)).det = (restriction R p⁻¹).det := by
    rw [det,det,← adjoint_toLinearMap,← LinearMap.det_toMatrix e.toBasis,
      LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]
  rw [he,restriction_det,restriction_det]
  apply eq_inv_of_mul_eq_one_left
  let t := Extension.planeAction R
  have hx : planeEnd Y T (p⁻¹ : P) * planeEnd Y T p = 1 := by
    change (t p⁻¹ * t p).toLinearMap = _
    rw [← map_mul,inv_mul_cancel,map_one];rfl
  rw [← map_mul,hx,map_one]

theorem opposite_norm (p : P) :
    ‖(E.complexBlock (W.opposite M hj R p)).det‖ =
      ‖(E.complexBlock (W.block M hj R p)).det‖⁻¹ := by
  have hx := E.det_power (W.opposite M hj R p) 1
  have hy := E.det_power (W.block M hj R p) 1
  rw [Real.rpow_one] at hx hy
  rw [hx,hy,W.opposite_det,abs_inv,Real.inv_rpow (abs_nonneg _)]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
