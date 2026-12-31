import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The nonexceptional limit makes the output head zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The nonexceptional limit makes the output head zero. -/
theorem pencil_induced_negative (hy : Permitted κ k Y) (hu : rows Y ≤ k)
    (hn : exceptional (orthogonal κ) k (cols Y) = false) :
    value (term κ k Y c) 0 = (0, 0) := by
  have hr : (changeRows κ k (rows Y) c).r = (0, 0) := by
    unfold changeRows
    rw [if_pos hu]
  have hlim := pencil_limit_right (c := c) hy hu
  rw [hn] at hlim
  have ha : (changeRows κ k (rows Y) c).a = (0, 0) :=
    hlim.symm.trans hr
  calc
    value (term κ k Y c) 0 = hd (term κ k Y c) := value_zero _
    _ = (changeRows κ k (rows Y) c).a := by rfl
    _ = (0, 0) := ha

end BMSZ.Theory.LeviExtension.Effective
