import CombUnipotent.Analysis.OpenCellCompactCoordinatesChart

/-! # Continuity of both block embeddings and the compact inclusion -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open scoped InnerProductSpace
open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

namespace SplitCoordinates
variable {C C' C₀ W F k} (a : F.SplitCoordinates C C' C₀ W k)
open Cayley OneParam Filter
attribute [local instance] locally
variable (hd : ∀ x y, W.d x y = M.form x y) {G₀ : Type*} [Group G₀]
  {j₁ : A.native.K →* U.native.K}
  (hY : Stabilizers Y A.native.K.subtype j₁)

include a hd D₀ hj hY in
omit [FiniteDimensional ℝ Z] in
theorem continuous :
    Continuous F.j ∧ Continuous m₀ ∧ Continuous j₁ := by
  have hm : Continuous (B₀ ∘ m₀) := by
    simp_rw [Function.comp_def,← extend_action Y]
    exact (continuous_const.clm_comp
      (C.cont.clm_comp continuous_const)).add continuous_const
  have ha : Continuous (T ∘ F.j) := by
    apply continuous_clm_apply.mpr
    intro x
    simp only [Function.comp_apply,D₀.left]
    exact (C.cont.clm_apply continuous_const).prodMk continuous_const
  have hc := W.proper_ambient M hj hd a.image C₀.cont (C₀.finite (F.phase k).large).isCompact
  have he := proper_matrix B₀ C'.cont (W.closed_right M hj hd D₀ a.image)
    (C'.finite (F.phase k).target).isCompact
  obtain ⟨u,hu,⟨hv⟩⟩ := a.source_chart M hj D₀ hd hY
  have := FiniteDimensional.completeSpace ℝ ↥(lie (form (W := W) M) W.a)
  have h₁ := Direction.hom hc.isClosedMap (C₀.small (F.phase k).large) ha C.cont hu hv
  have h₂ := Direction.hom he.isClosedMap (C'.small (F.phase k).target) hm C.cont hu hv
  refine ⟨h₁,h₂,continuous_induced_rng.mpr ?_⟩
  exact (h₂.comp continuous_subtypeVal).congr (fun l ↦ hY.inclusion l)

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
