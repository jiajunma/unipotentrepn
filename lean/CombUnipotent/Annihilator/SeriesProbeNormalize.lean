import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Normalize a nonzero scalar test on one column. -/
theorem probe_normalize (X : Λ → V) (i : Λ) (g : V →ₗ[ℂ] ℂ) (hg : g (X i) ≠ 0) (hz : ∀ j, j ≠ i → g (X j) = 0) : ∃ L : V →ₗ[ℂ] ℂ, L (X i) = 1 ∧ ∀ j, j ≠ i → L (X j) = 0 := by
  refine ⟨(g (X i))⁻¹ • g, ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hg
  · intro j hj
    rw [LinearMap.smul_apply, smul_eq_mul, hz j hj, mul_zero]

end BMSZ.Counting.Continuation.AV.Packet
