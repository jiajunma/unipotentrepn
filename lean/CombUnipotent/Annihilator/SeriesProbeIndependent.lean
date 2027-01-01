import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeDual
import CombUnipotent.Annihilator.SeriesProbeSeparate
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Separation of both labels implies independence of the columns. -/
theorem probe_independent (X : Λ → V)
    (p : Λ → Δ)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (C : Λ → V →ₗ[ℂ] (τ → ℂ))
    (c : Λ → Λ → ℂ)
    (hv : ∀ i j, C i (X j) = c i j • χ (r j))
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hn : ∀ i, c i i ≠ 0)
    (hz : ∀ i j, p i ≠ p j → c i j = 0)
    (hi : LinearIndependent ℂ χ) :
    LinearIndependent ℂ X := by
  apply probe_dual X
  intro i
  exact probe_separate X p r χ C c hv hd hn hz hi i

end BMSZ.Counting.Continuation.AV.Packet
