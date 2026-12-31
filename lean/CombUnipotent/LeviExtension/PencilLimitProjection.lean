import CombUnipotent.LeviExtension.PencilLimitDiagonal
import CombUnipotent.LeviExtension.PencilLimitSum
import CombUnipotent.LeviExtension.PencilLimitSource
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The diagonal correction equals the removed pair, so the pencil sum applies -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The diagonal correction equals the removed pair, so the pencil sum applies. -/
theorem pencil_limit_projection {κ : Kind} {k : ℕ} {Y : SYD} {c : Signs} (hy : Permitted κ k Y) (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1) (ha : c ∈ choices κ k Y) : value (term κ k Y c) 2 + (if exceptional (orthogonal κ) k (cols Y) = false then value (term κ k Y c) 0 else (0,0)) = value Y 0 := by
  have hz : (changeRows κ k (rows Y) c).r ≤ hd Y := (hy.correct ha).bound
  have hsum :
      value (term κ k Y c) 2 + (changeRows κ k (rows Y) c).r = value Y 0 := by
    simpa only [term] using
      (pencil_limit_sum (Y := Y) (changeRows κ k (rows Y) c) hz)
  have hs :
      value (term κ k Y c) 0 = (changeRows κ k (rows Y) c).a := by
    simpa only [term] using
      (pencil_limit_source (Y := Y) (changeRows κ k (rows Y) c)).1
  have hr := pencil_limit_diagonal (c := c) hy hg
  have hcorr :
      (if exceptional (orthogonal κ) k (cols Y) = false then
          value (term κ k Y c) 0
        else (0, 0)) = (changeRows κ k (rows Y) c).r := by
    rw [hs, hr]
    cases he : exceptional (orthogonal κ) k (cols Y) <;> simp
  rw [hcorr]
  exact hsum

end BMSZ.Theory.LeviExtension.Effective
