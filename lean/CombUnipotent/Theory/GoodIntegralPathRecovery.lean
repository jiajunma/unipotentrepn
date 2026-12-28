import CombUnipotent.Theory.GoodIntegralPathInterval
import CombUnipotent.Theory.GoodIntegralPathGraph

/-! # The primitive reconstructs orbit differences from the regular differentiated profile -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open ContDiff

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]

namespace Joint

variable {C : CompactCoordinates K} {f : K → ℝ → ℂ}

set_option maxHeartbeats 600000 in
theorem recover (h : Joint C f) (k : K) {t : ℝ} (ht : t ∈ Segment) :
    primitive t (h.time_regular.path k) = f k t - f k 0 := by
  rw [primitive_apply]
  trans ∫ s in (0 : ℝ)..t, time f k s
  · apply intervalIntegral.integral_congr
    intro x hx
    have h₀ : x ∈ Segment := by
      obtain ⟨h₁,h₂⟩ := ht
      rcases Set.mem_uIcc.mp hx with hx | hx <;> constructor <;> linarith
    have e : clamp x = ⟨x,h₀⟩ := Set.projIcc_of_mem _ h₀
    have he : (clamp x).val = x := congrArg Subtype.val e
    simp only [path_apply,he]
  · have hc : Continuous (time f k) :=
      h.time_regular.continuous.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h.time_derivative k s)
      (hc.intervalIntegrable _ _)

end Joint
end Directional

end BMSZ.Theory.GoodIntegral
