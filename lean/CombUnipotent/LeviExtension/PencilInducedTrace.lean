import CombUnipotent.LeviExtension.PencilInducedEvaluation
import CombUnipotent.LeviExtension.PencilInducedMatrix
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Expand the nonzero trace and transfer its support to a permissible cycle -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {p : Signs} {m : SYD.Cycle} {v w : SYD.Point}

/-- Expand the nonzero trace and transfer its support to a permissible cycle. -/
theorem pencil_induced_trace (hU : Permitted κ k U) (hm : SYD.Over κ (cols U) p m) (h : inductionMap κ k m w ≠ 0) : ∃ W : SYD, cols W = cols U ∧ Permitted κ k W ∧ m (point W) ≠ 0 ∧ ∃ c ∈ choices κ k W, w = point (term κ k W c) := by
  obtain ⟨v, hv, hne⟩ := pencil_induced_evaluation h
  have hk : second (cols U) ≤ k := by
    rw [second_cols]
    exact hU.range
  obtain ⟨W, he, hW, hsig, hc⟩ := hm.at_point hU.positive hk hU.even hv
  subst v
  refine ⟨W, hc, hW, ?_, ?_⟩
  · exact Finsupp.mem_support_iff.mp hv
  · exact pencil_induced_matrix hne

end BMSZ.Theory.LeviExtension.Effective
