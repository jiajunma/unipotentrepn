import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeNormalize
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Simultaneous dual tests prove linear independence. -/
theorem probe_dual (X : Λ → V) (h : ∀ i, ∃ L : V →ₗ[ℂ] ℂ, L (X i) ≠ 0 ∧ ∀ j, j ≠ i → L (X j) = 0) : LinearIndependent ℂ X := by
  classical
  have hex : ∀ i, ∃ L : V →ₗ[ℂ] ℂ, L (X i) = 1 ∧ ∀ j, j ≠ i → L (X j) = 0 := by
    intro i
    obtain ⟨g, hg, hz⟩ := h i
    exact probe_normalize X i g hg hz
  choose L h1 h2 using hex
  apply LinearIndependent.of_pairwise_dual_eq_zero_one X L
  · intro i j hij
    exact h2 i j (Ne.symm hij)
  · exact h1

end BMSZ.Counting.Continuation.AV.Packet
