import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Component sums are preserved by the index shift and boundary correction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Component sums are preserved by the index shift and boundary correction. -/
theorem pencil_induced_sum (ha : ∀ n : ℕ, (SYD.value F n).1 + (SYD.value F n).2 = (SYD.value A n).1 + (SYD.value A n).2) (n : ℕ) :
    let r := SYD.value F (n + 2) + (if n = 0 ∧ δ = false then SYD.value F 0 else (0, 0))
    let t := SYD.value A (n + 2) + (if n = 0 ∧ δ = false then SYD.value A 0 else (0, 0))
    r.1 + r.2 = t.1 + t.2 := by
  dsimp only
  by_cases h : n = 0 ∧ δ = false
  · simp only [if_pos h, Prod.fst_add, Prod.snd_add]
    have h₁ := ha (n + 2)
    have h₀ := ha 0
    omega
  · simp only [if_neg h]
    simpa using ha (n + 2)

end BMSZ.Theory.LeviExtension.Effective
