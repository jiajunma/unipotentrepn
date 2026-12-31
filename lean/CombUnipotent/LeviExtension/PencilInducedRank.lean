import CombUnipotent.LeviExtension.PencilInducedImage
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Derive the induced rank identity by the supplied image theorem -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Derive the induced rank identity by the supplied image theorem. -/
theorem pencil_induced_rank (hU : Permitted κ k U) (hg : k < rows U → orthogonal κ = true ∧ rows U = k + 1) (hf : HasShape F (induceComplex κ k (cols U))) : ∀ n : ℕ, (value (augment (if (exceptional (orthogonal κ) k (cols U)) = false then value F 0 else (0, 0)) F.tail.tail) n).1 + (value (augment (if (exceptional (orthogonal κ) k (cols U)) = false then value F 0 else (0, 0)) F.tail.tail) n).2 = (value U n).1 + (value U n).2 := by
  obtain ⟨c, hc⟩ := hU.nonempty
  exact pencil_induced_image hU hg hf hc

end BMSZ.Theory.LeviExtension.Effective
