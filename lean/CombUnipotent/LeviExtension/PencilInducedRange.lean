import CombUnipotent.LeviExtension.PencilInducedDiagonal
import CombUnipotent.LeviExtension.PencilInducedSplit
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The induced range belongs to the choices for either Boolean value of oddFree -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The induced range belongs to the choices for either Boolean value of oddFree. -/
theorem pencil_induced_range {κ : Kind} {k : ℕ} {Y : SYD} {b : Signs} (hu : rows Y ≤ k) (hb : RowOK κ.dual b) (hsize : b.1 + b.2 = k - rows Y) : b ∈ choices κ k Y := by
  classical
  cases hodd : oddFree κ with
  | false =>
      have hmem : b ∈ splits κ (k - rows Y) (eqPair (k - rows Y)) :=
        pencil_induced_split hodd hb hsize
      simpa [choices, hu, hodd] using hmem
  | true =>
      have hdiag : b.1 = b.2 := pencil_induced_diagonal hodd hb
      have hb_eq : b = eqPair ((k - rows Y) / 2) := by
        apply Prod.ext
        · change b.1 = (k - rows Y) / 2
          omega
        · change b.2 = (k - rows Y) / 2
          omega
      have hmem : b ∈ ({eqPair ((k - rows Y) / 2)} : Finset Signs) :=
        Finset.mem_singleton.mpr hb_eq
      simpa [choices, hu, hodd] using hmem

end BMSZ.Theory.LeviExtension.Effective
