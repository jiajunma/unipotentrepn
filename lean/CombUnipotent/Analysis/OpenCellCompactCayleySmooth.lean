import CombUnipotent.Analysis.OpenCellCompactCayleyTop

/-! # Every continuous inducing character is differentiable on the transverse factor -/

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
open ContinuousLinearMap Cayley
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)

include E hR hd hs hI R in
omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [IsTopologicalGroup J] [T2Space J] in
theorem smooth_at_matrix (hT : IsProperMap T) (hk : {g | T g = 1}.Finite)
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {u : N → P}
    (hu : u 0 = 1) (hu' : ContinuousAt u 0)
    (hL : DifferentiableAt ℝ ((T.comp P.subtype) ∘ u) 0)
    (c : P →* ℂ) (hc : Continuous c) : DifferentiableAt ℝ (c ∘ u) 0 := by
  let S := W.siegel M hR hj hd hs R hI hT
  have hk' : {x | S.T x = 1}.Finite := by
    have hf : ((Subtype.val : P → J) ⁻¹' {x | T x = 1}).Finite := hk.preimage Subtype.val_injective.injOn
    exact hf.subset (fun x hx ↦ W.origin_kernel M hR hj hd hs R hI hT x hx)
  apply S.matrix_derivative c E.central hc hk' hu hu'
  let e := (W.planeBasis M hR hj hd hs).toContinuousLinearEquiv.symm
  let L := e.arrowCongr e
  exact L.toContinuousLinearMap.differentiableAt.comp 0 hL
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
