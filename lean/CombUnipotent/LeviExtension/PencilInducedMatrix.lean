import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Extract the supporting term from the nonzero induced coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {p : Signs} {m : SYD.Cycle} {v w : SYD.Point}

/-- Extract the supporting term from the nonzero induced coefficient. -/
theorem pencil_induced_matrix
    (h : inductionMap κ k (Finsupp.single (point W) 1) w ≠ 0) :
    ∃ c ∈ choices κ k W, w = point (term κ k W c) := by
  have h' : inductionMap κ k (basis W) w ≠ 0 := h
  rw [inductionMap_basis] at h'
  have hw : w ∈ (induced κ k W).support := (Finsupp.mem_support_iff).mpr h'
  obtain ⟨c, hc, hceq⟩ := SYD.mem_support.mp hw
  exact ⟨c, hc, hceq.symm⟩

end BMSZ.Theory.LeviExtension.Effective
