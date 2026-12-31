import CombUnipotent.LeviExtension.PencilInducedSum
import CombUnipotent.LeviExtension.PencilInducedEntry
import CombUnipotent.LeviExtension.PencilInducedPair
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Restoring and comparing the induced pencil entries gives the row-sum identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Restoring and comparing the induced pencil entries gives the row-sum identity. -/
theorem pencil_induced_image (hU : Permitted κ k U)
    (hg : k < rows U → orthogonal κ = true ∧ rows U = k + 1)
    (hf : HasShape F (induceComplex κ k (cols U)))
    (hc : c ∈ choices κ k U) :
    ∀ n : ℕ, (value (augment (if (exceptional (orthogonal κ) k (cols U)) = false then value F 0 else (0, 0)) F.tail.tail) n).1 + (value (augment (if (exceptional (orthogonal κ) k (cols U)) = false then value F 0 else (0, 0)) F.tail.tail) n).2 = (value U n).1 + (value U n).2 := by
  intro n
  have ha : cols (term κ k U c) = induceComplex κ k (cols U) :=
    (hU.term_spec hc).2.2
  rw [pencil_induced_entry (F := F)
    (δ := exceptional (orthogonal κ) k (cols U)) n]
  rw [← pencil_limit_normalized hU hg hc n]
  exact pencil_induced_sum (F := F) (A := term κ k U c)
    (δ := exceptional (orthogonal κ) k (cols U))
    (fun m => pencil_induced_pair hf ha m) n

end BMSZ.Theory.LeviExtension.Effective
