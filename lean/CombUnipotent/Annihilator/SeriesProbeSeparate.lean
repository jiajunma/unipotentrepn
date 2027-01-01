import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeUnscaled
import CombUnipotent.Annihilator.SeriesProbeNonzero
import CombUnipotent.Annihilator.SeriesProbeVanish
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- A scalar functional separates each column from all the others. -/
theorem probe_separate (X : Λ → V)
    (p : Λ → Δ)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (C : Λ → V →ₗ[ℂ] (τ → ℂ))
    (c : Λ → Λ → ℂ)
    (hv : ∀ i j, C i (X j) = c i j • χ (r j))
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hn : ∀ i, c i i ≠ 0)
    (hz : ∀ i j, p i ≠ p j → c i j = 0)
    (hi : LinearIndependent ℂ χ)
    (i : Λ) :
    ∃ L : V →ₗ[ℂ] ℂ, L (X i) ≠ 0 ∧ ∀ j, j ≠ i → L (X j) = 0 := by
  obtain ⟨g, hg, hg0⟩ := probe_unscaled χ hi (r i)
  refine ⟨g.comp (C i), probe_nonzero X p r χ C c hv hn i g hg, ?_⟩
  intro j hne
  exact probe_vanish X p r χ C c hv hd hz i g hg0 j hne

end BMSZ.Counting.Continuation.AV.Packet
