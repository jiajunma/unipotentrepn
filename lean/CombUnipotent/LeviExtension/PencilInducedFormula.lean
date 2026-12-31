import CombUnipotent.LeviExtension.PencilInducedInverse
import CombUnipotent.LeviExtension.PencilInducedProjection
import CombUnipotent.LeviExtension.PencilInducedWitness

/-! # All signed points passing the split test have an inverse term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- All signed points passing the split test have an inverse term -/
theorem pencil_induced_formula
    (hU : Permitted κ k U) (hg : k < rows U → orthogonal κ = true ∧ rows U = k + 1)
    (ht : Typed κ F) (hf : HasShape F (induceComplex κ k (cols U)))
    (hs : exceptional (orthogonal κ) k (cols U) = true → value F 0 = eqPair 1) :
    ∃ Y : SYD, cols Y = cols U ∧ Permitted κ k Y ∧
      ∃ c ∈ choices κ k Y, point F = point (term κ k Y c) := by
  obtain ⟨Y, he, hy, hr⟩ := pencil_induced_inverse hU hg ht hf
  refine ⟨Y, he, hy, ?_⟩
  obtain ⟨hrows, hex⟩ := pencil_induced_projection (κ := κ) (k := k) he
  apply pencil_induced_witness hy
  · intro hk
    rw [hrows] at hk ⊢
    exact hg hk
  · exact ht
  · rw [he]
    exact hf
  · intro n
    rw [he]
    exact hr n
  · intro hse
    apply hs
    rw [← hex]
    exact hse

end BMSZ.Theory.LeviExtension.Effective
