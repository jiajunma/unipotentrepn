import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Compute the first term using the exceptional weight constraint -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Compute the first term using the exceptional weight constraint. -/
theorem pencil_induced_center (hy : Permitted κ k Y) (hc : c ∈ choices κ k Y) (hu : rows Y ≤ k) (hx : exceptional (orthogonal κ) k (cols Y) = true) : SYD.value (term κ k Y c) 0 = eqPair 1 := by
  have horth : orthogonal κ = true := by
    cases h : orthogonal κ with
    | false =>
        have hx' := hx
        simp [exceptional, first_cols, hu, h] at hx'
    | true => rfl
  have hrem : (k - rows Y) % 2 = 1 := by
    simpa [exceptional, first_cols, hu, horth] using hx
  have hodd : oddFree κ = true := by
    cases h : oddFree κ with
    | false =>
        have hw := hy.weight
        simp [SYD.multiplicity, first_cols, hu, horth, hrem, h] at hw <;> omega
    | true => rfl
  rw [SYD.value_zero]
  have hhead : hd (term κ k Y c) = (changeRows κ k (rows Y) c).a := rfl
  rw [hhead]
  simp only [changeRows, if_pos hu, if_pos hodd, hrem]

end BMSZ.Theory.LeviExtension.Effective
