import CombUnipotent.LeviExtension.PencilInducedIdentity
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Pointwise equality follows by separating indices zero, one, and at least two -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Pointwise equality follows by separating indices zero, one, and at least two. -/
theorem pencil_induced_equation (hy : Permitted κ k Y) (hc : c ∈ choices κ k Y) (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1) (hr : ∀ n : ℕ, SYD.value Y n = SYD.value F (n + 2) + (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then SYD.value F 0 else (0, 0))) (h0 : SYD.value F 0 = SYD.value (term κ k Y c) 0) (h1 : SYD.value F 1 = SYD.value (term κ k Y c) 1) : point F = point (term κ k Y c) := by
  apply point_eq.mpr
  intro i
  cases i with
  | zero => exact h0
  | succ i =>
      cases i with
      | zero => exact h1
      | succ j =>
          have hC :
              (if j = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then
                  SYD.value F 0
                else (0, 0)) =
              (if j = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then
                  SYD.value (term κ k Y c) 0
                else (0, 0)) := by
            by_cases h : j = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false
            · simp [h, h0]
            · simp [h]
          have hEq :=
            ((pencil_limit_normalized hy hg hc j).trans (hr j)).symm
          rw [← hC] at hEq
          apply Prod.ext
          · exact Nat.add_right_cancel (congrArg Prod.fst hEq)
          · exact Nat.add_right_cancel (congrArg Prod.snd hEq)

end BMSZ.Theory.LeviExtension.Effective
