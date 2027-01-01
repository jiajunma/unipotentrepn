import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Composing a test with a scalar functional reads off the corresponding scalar. -/
theorem probe_at (X : Λ → V) (p : Λ → Δ) (r : Λ → β) (χ : β → τ → ℂ) (C : Λ → V →ₗ[ℂ] (τ → ℂ)) (c : Λ → Λ → ℂ) (hv : ∀ i j, C i (X j) = c i j • χ (r j)) (g : (τ → ℂ) →ₗ[ℂ] ℂ) (i j : Λ) : (g.comp (C i)) (X j) = c i j * g (χ (r j)) := by
  rw [LinearMap.comp_apply, hv i j, map_smul, smul_eq_mul]

end BMSZ.Counting.Continuation.AV.Packet
