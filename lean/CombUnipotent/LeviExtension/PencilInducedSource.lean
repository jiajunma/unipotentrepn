import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The goal reduces to the odd-free split condition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The goal reduces to the odd-free split condition. -/
theorem pencil_induced_source (hu : k < rows Y) (ho : oddFree κ = true) (ha : RowOK κ a) (ht : a.1 + a.2 = rows Y - k) (hb : a ≤ hd Y) : a ∈ choices κ k Y := by
  have hnot : ¬ rows Y ≤ k := not_le.mpr hu
  simp only [choices, hnot, ho, ↓reduceIte]
  refine mem_splits.mpr ⟨ht, hb, ?_⟩
  simpa only [RowOK, ho, ↓reduceIte] using ha

end BMSZ.Theory.LeviExtension.Effective
