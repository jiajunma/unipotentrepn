import CombUnipotent.LeviExtension.PencilInducedTarget
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The reference term gives the residual sum and forces the second value to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The reference term gives the residual sum and forces the second value to vanish. -/
theorem pencil_induced_residual (hL : k < rows Y) (ho : oddFree κ = true)
    (hc : c ∈ choices κ k Y)
    (h : ∀ n : ℕ, (SYD.value F n).1 + (SYD.value F n).2 =
      (SYD.value (term κ k Y c) n).1 + (SYD.value (term κ k Y c) n).2) :
    (SYD.value F 0).1 + (SYD.value F 0).2 = rows Y - k ∧ SYD.value F 1 = (0, 0) := by
  obtain ⟨ht0, ht1⟩ := pencil_induced_target (a := c) hL ho
  have hnk : ¬ rows Y ≤ k := not_le.mpr hL
  simp only [choices] at hc
  rw [if_neg hnk] at hc
  rw [if_pos ho] at hc
  have hcsum : c.1 + c.2 = rows Y - k := (mem_splits.mp hc).1
  have h0 := h 0
  rw [ht0] at h0
  change (SYD.value F 0).1 + (SYD.value F 0).2 = c.1 + c.2 at h0
  have hsum : (SYD.value F 0).1 + (SYD.value F 0).2 = rows Y - k :=
    h0.trans hcsum
  have h1 := h 1
  rw [ht1] at h1
  change (SYD.value F 1).1 + (SYD.value F 1).2 = 0 at h1
  have hxle : (SYD.value F 1).1 ≤
      (SYD.value F 1).1 + (SYD.value F 1).2 :=
    Nat.le_add_right _ _
  have hyle : (SYD.value F 1).2 ≤
      (SYD.value F 1).1 + (SYD.value F 1).2 := by
    calc
      (SYD.value F 1).2 ≤ (SYD.value F 1).2 + (SYD.value F 1).1 :=
        Nat.le_add_right _ _
      _ = (SYD.value F 1).1 + (SYD.value F 1).2 :=
        Nat.add_comm _ _
  rw [h1] at hxle hyle
  have hx0 : (SYD.value F 1).1 = 0 :=
    Nat.le_antisymm hxle (Nat.zero_le _)
  have hy0 : (SYD.value F 1).2 = 0 :=
    Nat.le_antisymm hyle (Nat.zero_le _)
  have hval : SYD.value F 1 = (0, 0) := by
    apply Prod.ext
    · exact hx0
    · exact hy0
  exact ⟨hsum, hval⟩

end BMSZ.Theory.LeviExtension.Effective
