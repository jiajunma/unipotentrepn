import CombUnipotent.LeviExtension.PencilInducedFixed
import CombUnipotent.LeviExtension.PencilInducedRange
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Prove membership by separating the oddFree cases -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Prove membership by separating the oddFree cases. -/
theorem pencil_induced_basis (hu : rows Y ≤ k) (hc : c ∈ choices κ k Y) (hb : RowOK κ.dual b) (hs : b.1 + b.2 = c.1 + c.2) : b ∈ choices κ k Y := by
  by_cases h : oddFree κ = true
  · simp only [choices, if_pos hu, if_pos h, Set.mem_singleton_iff, Finset.mem_singleton] at hc ⊢
    have hceq : c.1 + c.2 = (k - rows Y) / 2 + (k - rows Y) / 2 :=
      congrArg (fun x : Signs => x.1 + x.2) hc
    have hdiag : b.1 = b.2 := pencil_induced_diagonal h hb
    have hdouble : b.1 + b.1 = (k - rows Y) / 2 + (k - rows Y) / 2 :=
      (congrArg (fun x => b.1 + x) hdiag).trans (hs.trans hceq)
    have hmul : 2 * b.1 = 2 * ((k - rows Y) / 2) := by
      rw [two_mul, two_mul]
      exact hdouble
    have hb1 : b.1 = (k - rows Y) / 2 :=
      mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) hmul
    have hb2 : b.2 = (k - rows Y) / 2 := hdiag.symm.trans hb1
    apply Prod.ext
    · exact hb1
    · exact hb2
  · have hc' := hc
    simp only [choices, if_pos hu, if_neg h] at hc'
    have hcsum : c.1 + c.2 = k - rows Y := (mem_splits.mp hc').1
    exact pencil_induced_range hu hb (hs.trans hcsum)

end BMSZ.Theory.LeviExtension.Effective
