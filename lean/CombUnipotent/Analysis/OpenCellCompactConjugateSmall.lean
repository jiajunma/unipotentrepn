import CombUnipotent.Analysis.OpenCellCompactConjugateLift

/-! # The small one-parameter subgroups and the parabolic spanning condition -/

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

open Cayley OneParam Filter ContinuousLinearMap
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv
variable (hd : ∀ x y, W.d x y = M.form x y)
  (hY : Stabilizers Y A.native.K.subtype a.inclusion)
  (hs : Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z)
  (hc : ∀ h, B₀ h = 1 → h ∈ Q.R)

include a D₀ hd hY hc in
omit [FiniteDimensional ℝ Z] in
theorem small_axis {L : D' →L[ℝ] D'} (h : L ∈ lie (W.smallForm M) W.b)
    (hv : ∀ u z, ∃ w, L (Y.j u + Y.l z) = Y.l w) :
    ∃ d ∈ directions (A := A) (U := U) m₀ η, ∀ t, B₀ (d t) = NormedSpace.exp (t • L) := by
  have hk := C'.finite (F.phase k).target
  have hB := proper_matrix B₀ C'.cont (W.closed_right M (a.middle M hd) hd D₀ a.image)
    hk.isCompact
  have he (X) (hX : X ∈ lie (W.smallForm M) W.b) (t : ℝ) :
      NormedSpace.exp (t • X) ∈ Set.range B₀ := by
    have he := exp_preserves _ _ X hX t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    obtain ⟨g,hg⟩ := C'.full a.right e he.2 (fun x y ↦ by
      rw [← W.small_apply M hd,← W.small_apply M hd]
      exact he.1 x y)
    exact ⟨g,ContinuousLinearMap.ext hg⟩
  obtain ⟨d,hd',he'⟩ := direction B₀ _ hB.isClosedMap hk he ⟨L,h⟩
  exact ⟨d,⟨hd',Or.inr (Or.inr (exp_small D₀ hv hY (lift_central_kernel (Y := Y) hc) he'))⟩,he'⟩

include a D₀ hd hY hc hs in
theorem tangent_axes :
    MatrixAdjoint.Realized (E := ↥(lie (W.smallForm M) W.b)) B₀
      (directions (A := A) (U := U) m₀ η) (lie (W.smallForm M) W.b).subtypeL := by
  refine MatrixAdjoint.span_three _ ?_ (fun _ h ↦ h.1)
  intro X hX
  obtain ⟨L,hL,N,hN,V,hV,hv,he⟩ :=
    W.three_parts M (a.isometry M hd) (a.middle M hd) hd hs hX
  exact ⟨_,_,_,he,a.compact_axis M D₀ hd hL,a.middle_axis M D₀ hd hY hN,
    a.small_axis M D₀ hd hY hc hV hv⟩

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
