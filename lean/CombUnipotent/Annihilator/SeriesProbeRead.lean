import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeApply
import CombUnipotent.Annihilator.SeriesSignTest
import CombUnipotent.Annihilator.SeriesSignScale
import CombUnipotent.Annihilator.SeriesSignExtract
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Projection of a product of residual and sign tests. -/
theorem probe_read
    (A : Finset ι)
    (T : τ → (ι → Bool) → V →ₗ[ℂ] ℂ)
    (x : V)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ)
    (y : τ → ℂ)
    (h : ∀ t s, T t s x = y t * (∑ k ∈ u, w k * cubeWord (F k) s))
    (t : τ) :
    probeMap A T x t = y t * probeWeight A u F w := by
  rw [probe_apply, cube_test]
  have h' : (fun s ↦ T t s x) =
      (fun s ↦ y t * (∑ k ∈ u, w k * cubeWord (F k) s)) := by
    funext s
    exact h t s
  rw [h', cube_scale A (y t), cube_extract A u F w]
  rfl

end BMSZ.Counting.Continuation.AV.Packet
