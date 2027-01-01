import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeAt
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- The two tests jointly kill every other column. -/
theorem probe_vanish
    (X : Λ → V)
    (p : Λ → Δ)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (C : Λ → V →ₗ[ℂ] (τ → ℂ))
    (c : Λ → Λ → ℂ)
    (hv : ∀ i j, C i (X j) = c i j • χ (r j))
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hz : ∀ i j, p i ≠ p j → c i j = 0)
    (i : Λ)
    (g : (τ → ℂ) →ₗ[ℂ] ℂ)
    (hg : ∀ b, b ≠ r i → g (χ b) = 0)
    (j : Λ)
    (hne : j ≠ i) :
    (g.comp (C i)) (X j) = 0 := by
  rw [probe_at X p r χ C c hv g i j]
  by_cases e : p i = p j
  · have hri : r j ≠ r i := by
      intro h
      exact hne (hd i j e h.symm).symm
    rw [hg (r j) hri, mul_zero]
  · rw [hz i j e, zero_mul]

end BMSZ.Counting.Continuation.AV.Packet
