import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Evaluating the projected family at a residual test. -/
theorem probe_apply (A : Finset ι) (T : τ → (ι → Bool) → V →ₗ[ℂ] ℂ) (x : V) (t : τ) : probeMap A T x t = cubeTest A (T t) x := by rfl

end BMSZ.Counting.Continuation.AV.Packet
