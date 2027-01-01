import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRead
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- The projected function is the residual row times the matched coefficient. -/
theorem probe_row
    (A : Finset ι)
    (T : τ → (ι → Bool) → V →ₗ[ℂ] ℂ)
    (x : V)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ)
    (y : τ → ℂ)
    (h : ∀ t s, T t s x = y t * (∑ k ∈ u, w k * cubeWord (F k) s)) :
    probeMap A T x = probeWeight A u F w • y := by
  funext t
  rw [probe_read A T x u F w y h t, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

end BMSZ.Counting.Continuation.AV.Packet
