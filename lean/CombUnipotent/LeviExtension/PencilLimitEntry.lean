import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # At the pencil limit both sides reduce to c -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- At the pencil limit both sides reduce to c. -/
theorem pencil_limit_entry (hy : Permitted κ k Y) (hu : rows Y = k+1) (h : orthogonal κ = true) : (changeRows κ k (rows Y) c).r = if exceptional (orthogonal κ) k (cols Y) then (0,0) else (changeRows κ k (rows Y) c).a := by
  have he : exceptional (orthogonal κ) k (cols Y) = false :=
    pencil_limit_left hu h
  have hodd : oddFree κ = true :=
    pencil_limit_grading hy hu h
  have hle : ¬ rows Y ≤ k := by
    rw [hu]
    omega
  rw [he]
  simp [changeRows, hle, hodd]

end BMSZ.Theory.LeviExtension.Effective
