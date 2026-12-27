import CombUnipotent.Analysis.OpenCellCompactMetaplecticImage

/-! # Continuity of the middle matrix map -/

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
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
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

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum

def projection : A.G →* U.H := Classical.choose p.exists_projection

theorem projection_iff (g u) : U.native.cover.proj u = p.projection g ↔ p.Acts g u :=
  Classical.choose_spec p.exists_projection g u

theorem projection_entry (g : A.G) (x : U.V) :
    (U.matrix.rep (p.projection g)).val x = C'.e.symm (p.block g (C'.e x)) := by
  obtain ⟨u,hu⟩ := U.native.cover.onto (p.projection g)
  have he : B₀ u = p.block g := p.acts_iff.mp ((p.projection_iff g u).mp hu)
  apply C'.e.injective
  rw [C'.e.apply_symm_apply,← he,C'.action,← hu]
  rfl

theorem continuous_projection : Continuous p.projection := by
  apply U.native.native.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  let b := U.space.polarBasis
  let f := ((b.coord i).restrictScalars ℝ).comp C'.e.symm.toLinearMap
  refine (f.continuous_of_finiteDimensional.comp
    (p.block_cont.clm_apply (continuous_const (y := C'.e (b j))))).congr ?_
  intro g
  change f (p.block g (C'.e (b j))) =
    LinearMap.toMatrix b b (U.matrix.rep (p.projection g)).val.toLinearMap i j
  rw [LinearMap.toMatrix_apply,LinearEquiv.coe_toLinearMap,p.projection_entry]
  rfl

end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
