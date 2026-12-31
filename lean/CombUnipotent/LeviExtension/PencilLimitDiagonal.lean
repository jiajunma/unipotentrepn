import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitEntry
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The diagonal identity follows by splitting on rows Y ≤ k -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The diagonal identity follows by splitting on rows Y ≤ k. -/
theorem pencil_limit_diagonal (hy : Permitted κ k Y)
    (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1) :
    (changeRows κ k (rows Y) c).r =
      if exceptional (orthogonal κ) k (cols Y) then (0, 0)
      else (changeRows κ k (rows Y) c).a := by
  by_cases hle : rows Y ≤ k
  · exact pencil_limit_right (c := c) hy hle
  · have hlt : k < rows Y := Nat.lt_of_not_ge hle
    obtain ⟨ho, hu⟩ := hg hlt
    exact pencil_limit_entry (c := c) hy hu ho

end BMSZ.Theory.LeviExtension.Effective
