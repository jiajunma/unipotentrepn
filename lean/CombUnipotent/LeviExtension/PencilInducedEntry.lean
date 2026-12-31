import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The augmented-list formula follows by case analysis on `n` -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The augmented-list formula follows by case analysis on `n`. -/
theorem pencil_induced_entry (n : ℕ) : SYD.value (augment (if δ = false then SYD.value F 0 else (0,0)) F.tail.tail) n = SYD.value F (n+2) + (if n = 0 ∧ δ = false then SYD.value F 0 else (0,0)) := by
  let t : Signs := if δ = false then SYD.value F 0 else (0,0)
  let X : SYD := F.tail.tail
  change SYD.value (augment t X) n =
    SYD.value F (n + 2) + (if n = 0 ∧ δ = false then SYD.value F 0 else (0,0))
  have hX : ∀ r : ℕ, SYD.value X r = SYD.value F (r + 2) := by
    intro r
    calc
      SYD.value X r = SYD.value F.tail (r + 1) :=
        (value_succ F.tail r).symm
      _ = SYD.value F (r + 2) := by
        have h := value_succ F (r + 1)
        simpa [Nat.add_assoc] using h.symm
  cases n with
  | zero =>
      conv_lhs =>
        rw [value_zero, hd_augment, ← value_zero, hX 0]
      by_cases hδ : δ = false <;> simp [t, hδ, add_comm]
  | succ m =>
      have hleft : SYD.value (augment t X) (m + 1) =
          SYD.value F ((m + 1) + 2) := by
        calc
          SYD.value (augment t X) (m + 1) =
              SYD.value (augment t X).tail m := value_succ _ m
          _ = SYD.value X.tail m := by rw [tail_augment]
          _ = SYD.value X (m + 1) := (value_succ X m).symm
          _ = SYD.value F ((m + 1) + 2) := hX (m + 1)
      rw [hleft]
      simp

end BMSZ.Theory.LeviExtension.Effective
