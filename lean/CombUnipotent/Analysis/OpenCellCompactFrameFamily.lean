import CombUnipotent.Analysis.OpenCellCompactFrameCoordinates

/-! # Building the complete defining-space frame of Section 10 from the signatures -/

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

open Polar.Lie Classification
open OpenCell.Compact.Wallach
open scoped InnerProductSpace
namespace Family
open NativeCoordinates
variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  (F : Family A U R s xs q) (k : Cases s xs)


/-- A real coordinate choice on the two ends and a null flag in the
orthogonal complement of the middle summand. -/
structure Coordinates (F : Family A U R s xs q) (k : Cases s xs) where
  first : Metric A
  second : Metric U
  split : NativeDecomposition A U (kappa s xs.sum (q.1+q.2))
  size : U.sig.dim = A.sig.dim + 2 * kappa s xs.sum (q.1+q.2)

/-- Conversely every family over the nonempty input fibre admits such coordinates. -/
def coordinates (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    F.Coordinates k := by
  have hs := F.split h hv k
  exact ⟨standard A,standard U,Classical.choice (NativeDecomposition.exists_decomposition hs),
    hs.target⟩

namespace Coordinates
variable {F k} (u : F.Coordinates k)

def sum : R.V ≃ₗ[ℝ] u.first.Y × u.second.Y :=
  ((F.d k).space.e.restrictScalars ℝ).trans (u.first.e.prodCongr u.second.e)

def C₀ := NativeCoordinates.coordinates (S := A) u.first.e
def C₂ := NativeCoordinates.coordinates (S := U) u.second.e
def C₃ := NativeCoordinates.coordinates (S := R) u.sum

def frame : NativeFrame u.C₀ u.C₂ u.C₃ F k (u.split.flagReal u.C₂) :=
  u.split.frame _ _ _ u.first.metric u.second.metric (fun _ ↦ rfl) u.size

end Coordinates

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
