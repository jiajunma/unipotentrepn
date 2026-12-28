import CombUnipotent.Theory.GoodIntegralOscillatorRallis
import CombUnipotent.Analysis.OpenCellGeometryOpen
import CombUnipotent.Analysis.QuotientDualGraph

/-! # The compact integral on an actual Haar quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

section Metric

variable {K X : Type*} [MeasurableSpace K] [TopologicalSpace K] [CompactSpace K] [BorelSpace K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  (dk : Measure K) [IsFiniteMeasure dk] (e : X →L[ℂ] C(K,ℂ))

def image : X →L[ℂ] Lp ℂ 2 dk := (ContinuousMap.toLp 2 dk ℂ).comp e

def metric : Positive.Form X :=
  ((innerₛₗ ℂ).comp (image dk e).toLinearMap).compl₂ (image dk e).toLinearMap

theorem formula (x y : X) :
    metric dk e x y = ∫ k, e y k * conj (e x k) ∂dk := by
  change ⟪image dk e x,image dk e y⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) dk (𝕜 := ℂ) (e x),
    ContinuousMap.coeFn_toLp (p := 2) dk (𝕜 := ℂ) (e y)] with k hx hy
  exact (congrArg₂ (Inner.inner ℂ) hx hy).trans (RCLike.inner_apply ..)

theorem continuous_metric :
    Continuous fun z : X × X ↦ metric dk e z.1 z.2 :=
  ((image dk e).continuous.comp continuous_fst).inner
    ((image dk e).continuous.comp continuous_snd)

theorem positive [dk.IsOpenPosMeasure] (he : Function.Injective e)
    (x : X) (hx : x ≠ 0) : 0 < (metric dk e x x).re := by
  have hi : Function.Injective (image dk e) := (ContinuousMap.toLp_injective dk).comp he
  have hn : image dk e x ≠ 0 := (map_ne_zero_iff _ hi).mpr hx
  change 0 < RCLike.re ⟪image dk e x,image dk e x⟫_ℂ
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr hn) 2

end Metric

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
