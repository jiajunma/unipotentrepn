import CombUnipotent.LeviExtension.PencilSlicePositive
import CombUnipotent.LeviExtension.PencilSliceNegative
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The pencil slice dimension identity follows by splitting on first xs ≤ k -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- The pencil slice dimension identity follows by splitting on first xs ≤ k. -/
theorem pencil_slice_dimension {k : ℕ} {xs : DualPart} {o : Bool} (hg : k < first xs → o = true ∧ first xs = k + 1) : (collapsed o k (first xs)).c + (if exceptional o k xs = false then (collapsed o k (first xs)).a - (collapsed o k (first xs)).b else 0) = first xs := by
  by_cases h : first xs ≤ k
  · exact pencil_slice_positive h
  · have hk : k < first xs := by omega
    exact pencil_slice_negative hk (hg hk).1

end BMSZ.Theory.LeviExtension.Effective
