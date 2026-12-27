import CombUnipotent.Analysis.OpenCellCompactCoordinatesQuarter

/-! # The dimensions of the real induction plane in the native chart -/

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

namespace MatrixCoordinates
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : S.G →* (V →L[ℝ] V)}

theorem rank (c : MatrixCoordinates S T) : Module.finrank ℝ V = 2 * S.sig.dim := by
  rw [← c.e.finrank_eq,← Module.finrank_mul_finrank ℝ ℂ S.V,Complex.finrank_real_complex,S.rank]

end MatrixCoordinates

namespace Family
variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (F : Family A U R s xs q) (k : Cases s xs)

include C C' F k in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem dimensions (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hz : Module.finrank ℝ Z = 2 * kappa s xs.sum (q.1+q.2)) :
    Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z := by
  rw [C.rank,C'.rank,ActualMargins.Split.target (F.split h hv k),hz]
  ring

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
