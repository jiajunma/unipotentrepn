import CombUnipotent.Analysis.OpenCellCompactWalAdjoint

/-! # The trace calculation in the defining classical plane -/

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

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open ContinuousLinearMap Siegel

theorem plane_axes :
    Radical.Axes (complexI p.E) (conjugationJ p.E p.J) (sign U) p.datum.sign := by
  let u := complexPlane p.E p.J cases_sign p.conj_square
  refine ⟨cases_sign,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change U.space.d.re = 1 ∨ U.space.d.re = -1
    rcases U.space.d_cases with h|h <;> simp [h]
  · exact ContinuousLinearMap.ext u.ii
  · exact ContinuousLinearMap.ext u.jj
  · exact ContinuousLinearMap.ext (fun x ↦ neg_eq_iff_eq_neg.mp (u.ji x).symm)
  · rw [← p.axis_I,p.op_orth]
  · rw [← p.axis_I,p.op_orth']
  · rw [← p.axis_J,p.op_orth]
  · rw [← p.axis_J,p.op_orth']

theorem dim_plane : Module.finrank ℝ (hilbertPlane p.Y).range = R.sig.dim := by
  have h := hilbertPlane_dim p.Y p.size
  rw [(WithLp.linearEquiv 2 ℝ (D×D')).finrank_eq,C₀.rank] at h
  omega

theorem rad_rank :
    (Module.finrank ℝ p.datum.rad : ℝ) =
      (R.sig.dim : ℝ) * (R.sig.dim - 2*p.datum.sign*sign U) / 8 := by
  rw [← p.dim_plane]
  apply p.plane_axes.rank
  intro X
  change ((∀ i, X*p.datum.dual i = p.datum.a i*X) ∧ _) ↔ _
  simp only [p.op_dual,← and_assoc]
  exact and_congr_left' (p.paper.commutant X)

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
