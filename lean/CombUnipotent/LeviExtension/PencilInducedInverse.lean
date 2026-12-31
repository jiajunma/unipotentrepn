import CombUnipotent.LeviExtension.PencilInducedModel
import CombUnipotent.LeviExtension.PencilInducedLeft
import CombUnipotent.LeviExtension.PencilInducedSign
import CombUnipotent.LeviExtension.PencilInducedRank
import CombUnipotent.LeviExtension.PencilInducedEntry
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The induced model supplies the required column-preserving witness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The induced model supplies the required column-preserving witness. -/
theorem pencil_induced_inverse {κ : Kind} {k : ℕ} {U : SYD} {F : SYD} (hU : Permitted κ k U) (hg : k < rows U → orthogonal κ = true ∧ rows U = k + 1) (ht : Typed κ F) (hf : HasShape F (induceComplex κ k (cols U))) : ∃ Y : SYD, cols Y = cols U ∧ Permitted κ k Y ∧ ∀ n : ℕ, SYD.value Y n = SYD.value F (n + 2) + (if n = 0 ∧ (exceptional (orthogonal κ) k (cols U)) = false then SYD.value F 0 else (0,0)) := by
  let W : SYD := augment (if (exceptional (orthogonal κ) k (cols U)) = false then SYD.value F 0 else (0, 0)) F.tail.tail
  have htyped : Typed κ W :=
    pencil_induced_sign κ F (δ := exceptional (orthogonal κ) k (cols U)) ht
  have hsum : ∀ n : ℕ, (SYD.value W n).1 + (SYD.value W n).2 = (SYD.value U n).1 + (SYD.value U n).2 :=
    pencil_induced_rank hU hg hf
  obtain ⟨Y, he, hp, hy⟩ := pencil_induced_left (W := W) htyped hsum
  have hmodel : Permitted κ k Y := pencil_induced_model hU he hy
  refine ⟨Y, he, hmodel, ?_⟩
  intro n
  exact (point_eq.mp hp n).trans
    (pencil_induced_entry (F := F) (δ := exceptional (orthogonal κ) k (cols U)) n)

end BMSZ.Theory.LeviExtension.Effective
