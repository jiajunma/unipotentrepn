import CombUnipotent.Analysis.OpenCellCompactSiegelPlane

/-! # The image of the given parabolic in paired coordinates -/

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

open Siegel.Datum

theorem basis_second (x : ↥(hilbertPlane Y).range × ↥(hilbertPlane Y).range) :
    (WithLp.toLp 2 (W.planeBasis M hR hj hd hs x) ∈ (hilbertPlane Y).range) ↔ x.2 = 0 := by
  constructor
  · intro hx
    let y : ↥(hilbertPlane Y).range := ⟨_,hx⟩
    have h : x = (y,0) := by
      apply (W.planeBasis M hR hj hd hs).injective
      rw [W.basis_zero]
    exact congrArg Prod.snd h
  · intro h
    rw [show x = (x.1,0) from Prod.ext rfl h,W.basis_zero]
    exact x.1.prop

theorem basis_preserves (R : Diagonal Y P T a b) (p : P) :
    (W.planeDatum M hj).preserving (conjugate (W.planeBasis M hR hj hd hs) T P p) := by
  let e := W.planeBasis M hR hj hd hs
  let f := conjugate e T P p
  have he (x) : e (f x) = T p (e x) := conjugate_apply _ _ _
  have h₁ (x y) : W.d (e x).2 (e y).2 - W.u (e x).1 (e y).1 =
      (W.planeDatum M hj).form x y := W.basis_form M hR hj hd hs x y
  have h₂ (i : I) (x) : e ((W.planeDatum M hj).extra i x) =
      (W.a i (e x).1,W.b i (e x).2) := W.basis_extra M hR hj hd hs i x
  constructor
  · intro x y
    change (W.planeDatum M hj).form (f x) (f y) = _
    rw [← h₁,← h₁,he,he,W.preserve]
  constructor
  · intro i x
    apply e.injective
    change e (f ((W.planeDatum M hj).extra i x)) = e ((W.planeDatum M hj).extra i (f x))
    rw [he,h₂,h₂,he,W.commute]
  · intro x
    apply (W.basis_second M hR hj hd hs _).mp
    rw [conjugate_apply,W.basis_zero]
    exact (parabolic R p).mp p.prop _ x.prop

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
