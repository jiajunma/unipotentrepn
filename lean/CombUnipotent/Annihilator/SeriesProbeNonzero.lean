import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeAt
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- A coordinate test does not vanish on its own column. -/
theorem probe_nonzero
    (X : Λ → V)
    (p : Λ → Δ)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (C : Λ → V →ₗ[ℂ] (τ → ℂ))
    (c : Λ → Λ → ℂ)
    (hv : ∀ i j, C i (X j) = c i j • χ (r j))
    (hn : ∀ i, c i i ≠ 0)
    (i : Λ)
    (g : (τ → ℂ) →ₗ[ℂ] ℂ) (hg : g (χ (r i)) = 1) :
    (g.comp (C i)) (X i) ≠ 0 := by
  rw [probe_at X p r χ C c hv g i i, hg, mul_one]
  exact hn i

end BMSZ.Counting.Continuation.AV.Packet
