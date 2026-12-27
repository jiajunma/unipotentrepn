import CombUnipotent.Analysis.OpenCellCompactQuadraticValue

/-! # The kernel and the diagonal block in the original coordinates -/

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
variable {K : Type*} [Group K] {i : K →* J}
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)
variable [TopologicalSpace J] (hI : W.Image i b) (ht : IsProperMap T)

theorem origin_kernel (p : P) (hp : (W.siegel M hR hj hd hs R hI ht).T p = 1) :
    T p = 1 := by
  let e := W.planeBasis M hR hj hd hs
  change Siegel.Datum.conjugate e T P p = 1 at hp
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← Siegel.Datum.conjugate_apply,hp]
  rfl

theorem origin_det (g : G) :
    |((W.siegel M hR hj hd hs R hI ht).top (diagonalLift R g)).det| = 1 := by
  let S := W.siegel M hR hj hd hs R hI ht
  change |(S.A (diagonalLift R g)).val.det| = 1
  rw [W.siegel_block M hR hj hd hs R hI ht]
  change |(restriction R (diagonalLift R g)).det| = 1
  rw [restriction_det,diagonal_det]

include E hR hd hs R ht hI in
theorem quadratic_linear (hk : ∀ p : P, T p = 1 → ψ p = 1)
    (g : G) : ψ (diagonalLift R g) ^ 2 = 1 := by
  exact (W.siegel M hR hj hd hs R hI ht).quadratic ψ E
    (fun p hp ↦ hk p (W.origin_kernel M hR hj hd hs R hI ht p hp)) _
    (W.origin_det M hR hj hd hs R hI ht g)

omit [TopologicalSpace J] in
theorem block_cont_image {X : Type*} [TopologicalSpace X] (u : X → G) (hu : Continuous (A ∘ u)) :
    Continuous (W.block M hj R ∘ diagonalLift R ∘ u) := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  rintro ⟨x,v,rfl⟩
  apply continuous_induced_rng.mpr
  have he : (fun t ↦ hilbertMatrix T (diagonalLift R (u t)) (hilbertPlane Y v)) =
      fun t ↦ hilbertPlane Y ((A ∘ u) t v.1,v.2) := by
    funext t
    exact congrArg (WithLp.toLp 2) (R.diagonal_matrix (u t) v.1 v.2)
  refine Continuous.congr ?_ (fun t ↦ (congrFun he t).symm)
  exact (hilbertPlane Y).continuous_of_finiteDimensional.comp
    ((hu.clm_apply continuous_const).prodMk continuous_const)
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
