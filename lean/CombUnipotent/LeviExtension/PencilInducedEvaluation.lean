import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Extract a nonzero basis induction term from the support expansion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {p : Signs} {m : SYD.Cycle} {v w : SYD.Point}

/-- Extract a nonzero basis induction term from the support expansion. -/
theorem pencil_induced_evaluation {κ : Kind} {k : ℕ} {m : SYD.Cycle} {w : SYD.Point}
    (h : inductionMap κ k m w ≠ 0) :
    ∃ v ∈ m.support, inductionMap κ k (Finsupp.single v 1) w ≠ 0 := by
  rw [map_expansion κ k m w] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, hv, right_ne_zero_of_mul hne⟩

end BMSZ.Theory.LeviExtension.Effective
