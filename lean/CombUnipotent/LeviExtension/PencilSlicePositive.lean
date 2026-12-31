import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Evaluate the collapsed triple and exceptional flag in the nonexceptional range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Evaluate the collapsed triple and exceptional flag in the nonexceptional range. -/
theorem pencil_slice_positive {k : ℕ} {xs : DualPart} {o : Bool} (hu : first xs ≤ k) : (collapsed o k (first xs)).c + (if exceptional o k xs = false then (collapsed o k (first xs)).a - (collapsed o k (first xs)).b else 0) = first xs := by
  simp only [collapsed, exceptional, if_pos hu]
  cases h : (o && (k - first xs) % 2 == 1) with
  | false => simp [h]
  | true => simp [h]

end BMSZ.Theory.LeviExtension.Effective
