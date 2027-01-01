import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBit
import CombUnipotent.Annihilator.SeriesRayRatio
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The remaining signed factor tends to one. -/
theorem ray_correction
    (s r : Bool)
    (u v : ℝ → ℝ)
    (h : Tendsto (fun t ↦ u t - v t) atTop atTop) :
    Tendsto (fun t ↦ rayCorrection s r (u t) (v t)) atTop (𝓝 1) := by
  have hr : Tendsto (fun t ↦ Real.exp (v t - u t)) atTop (𝓝 0) :=
    ray_ratio u v h
  have hm : Tendsto (fun t ↦ raySign r * Real.exp (v t - u t)) atTop
      (𝓝 (raySign r * 0)) :=
    hr.const_mul (raySign r)
  have hc : Tendsto (fun _ : ℝ ↦ raySign s) atTop (𝓝 (raySign s)) :=
    tendsto_const_nhds
  have hs : Tendsto (fun t ↦ raySign s - raySign r * Real.exp (v t - u t)) atTop
      (𝓝 (raySign s - raySign r * 0)) :=
    hc.sub hm
  simpa [rayCorrection, ray_bit] using hs.abs

end BMSZ.Counting.Continuation.AV.Packet
