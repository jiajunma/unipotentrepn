import CombUnipotent.Analysis.OpenCellCompactSiegelOnto

/-! # Matrices on the plane and the vector radical of the ambient stabilizer -/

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

def restriction (R : Diagonal Y P T a b) (p : P) : ↥(hilbertPlane Y).range →L[ℝ] ↥(hilbertPlane Y).range :=
  ((hilbertMatrix T p).restrict ((parabolic R p).mp p.prop)).toContinuousLinearMap

def block (R : Diagonal Y P T a b) (p : P) : (W.planeDatum M hj).levi := by
  refine ⟨restriction R p,fun n ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_⟩
  exact congrArg (WithLp.toLp 2) (W.commute n p x.val.ofLp)

def modulus (R : Diagonal Y P T a b) (p : P) : ℝ :=
  |((W.planeDatum M hj).change (W.block M hj R p)).det|

variable [TopologicalSpace J]
  (R : Diagonal Y P T a b) (hI : W.Image i b) (ht : IsProperMap T)

def siegel : (W.planeDatum M hj).Parabolic P :=
  (W.planeDatum M hj).realize (W.planeBasis M hR hj hd hs) ht (R.closed ht.continuous)
    (W.basis_preserves M hR hj hd hs R) (W.basis_onto M hR hj hd hs R hI)

theorem siegel_block (p : P) : (W.siegel M hR hj hd hs R hI ht).A p = W.block M hj R p := by
  let S := W.siegel M hR hj hd hs R hI ht
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply (WithLp.linearEquiv 2 ℝ _).injective
  have he : W.planeBasis M hR hj hd hs (S.T p (x,0)) =
      T p (W.planeBasis M hR hj hd hs (x,0)) := Siegel.Datum.conjugate_apply _ _ _
  rw [S.first,W.basis_zero,W.basis_zero] at he
  exact he

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
