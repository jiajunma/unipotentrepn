import CombUnipotent.LeviExtension.PencilInducedResidual
import CombUnipotent.LeviExtension.PencilInducedNonzero
import CombUnipotent.LeviExtension.PencilInducedSource
import CombUnipotent.LeviExtension.PencilInducedTarget
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The induced singular case produces the required matching choice -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The induced singular case produces the required matching choice. -/
theorem pencil_induced_singular {κ : Kind} {k : ℕ} {Y : SYD} {F : SYD} {c : Signs}
    (hy : Permitted κ k Y) (hc : c ∈ choices κ k Y) (hL : k < rows Y)
    (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1)
    (ht : Typed κ F)
    (h : ∀ n : ℕ, (value F n).1 + (value F n).2 =
      (value (term κ k Y c) n).1 + (value (term κ k Y c) n).2)
    (hr : ∀ n : ℕ, value Y n = value F (n+2) +
      (if n = 0 ∧ (exceptional (orthogonal κ) k (cols Y)) = false then value F 0 else (0,0))) :
    ∃ a ∈ choices κ k Y, value F 0 = value (term κ k Y a) 0 ∧
      value F 1 = value (term κ k Y a) 1 := by
  obtain ⟨horth, hu⟩ := hg hL
  have ho : oddFree κ = true := pencil_limit_grading hy hu horth
  have hx : exceptional (orthogonal κ) k (cols Y) = false := pencil_limit_left hu horth
  obtain ⟨size, vanish⟩ := pencil_induced_residual hL ho hc h
  have ha : RowOK κ (SYD.value F 0) := by
    rw [value_zero F]
    exact ht.head
  have bound : SYD.value F 0 ≤ hd Y := pencil_induced_nonzero hx hr
  have hmem : SYD.value F 0 ∈ choices κ k Y :=
    pencil_induced_source hL ho ha size bound
  obtain ⟨t0, t1⟩ := pencil_induced_target (a := SYD.value F 0) hL ho
  refine ⟨SYD.value F 0, hmem, t0.symm, ?_⟩
  exact vanish.trans t1.symm

end BMSZ.Theory.LeviExtension.Effective
