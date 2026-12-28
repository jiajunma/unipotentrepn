import CombUnipotent.Theory.GoodIntegralCompactDifferential

/-! # Ordinary coordinates and one-parameter subgroups on the compact picture -/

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

structure CompactCoordinates (K : Type) [TopologicalSpace K] [Group K] where
  E : Type
  [add : NormedAddCommGroup E]
  [moduleE : NormedSpace ℝ E]
  B : Type
  [ring : NormedRing B]
  [algebra : NormedAlgebra ℝ B]
  R : K →* B
  u : E → K
  v : B → E
  radial : Continuous R
  chart : Continuous u
  regular : ContDiff ℝ ∞ (R ∘ u)
  retract : ContDiffAt ℝ ∞ v 1
  near : ∀ᶠ k in 𝓝 1, u (v (R k)) = k
  line : ∀ d : ℝ → K, Direction d → ContDiff ℝ ∞ (R ∘ d)
  ordinary : Extension.smooth {d | Direction d} = Extension.ordinary u

attribute [instance] CompactCoordinates.add CompactCoordinates.moduleE
  CompactCoordinates.ring CompactCoordinates.algebra

def Joint (C : CompactCoordinates K) (f : K → ℝ → ℂ) : Prop :=
  ∀ k, ContDiff ℝ ∞ (fun z : C.E × ℝ ↦ f (k * C.u z.1) z.2)

namespace Joint

variable {C : CompactCoordinates K} {f : K → ℝ → ℂ}

theorem comp (h : Joint C f) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X → K} {p : X → ℝ} (hx : Continuous x) (hd : ContDiff ℝ ∞ (C.R ∘ x))
    (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (fun z ↦ f (x z) (p z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let y := x z
  have ht : Tendsto (fun w ↦ y⁻¹*x w) (𝓝 z) (𝓝 1) :=
    (continuous_const.mul hx).tendsto' _ _ (inv_mul_cancel y)
  have hs : ContDiff ℝ ∞ (fun w ↦ C.R (y⁻¹*x w)) := by
    simp_rw [map_mul]
    exact contDiff_const.mul hd
  have hm : ContDiffAt ℝ ∞ C.v (C.R (y⁻¹*x z)) := by
    rw [show y⁻¹*x z = 1 from inv_mul_cancel y,map_one]
    exact C.retract
  apply ((h y).contDiffAt.comp z ((hm.comp z hs.contDiffAt).prodMk
    hp.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [ht.eventually C.near] with w hw
  simp only [Function.comp_apply,hw,mul_inv_cancel_left]

theorem continuous (h : Joint C f) :
    Continuous fun z : K × ℝ ↦ f z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  have ht : Tendsto (fun w : K × ℝ ↦ z.1⁻¹*w.1) (𝓝 z) (𝓝 1) :=
    (continuous_const.mul continuous_fst).tendsto' _ _ (inv_mul_cancel z.1)
  have hs : ContinuousAt (fun w : K × ℝ ↦ C.R (z.1⁻¹*w.1)) z :=
    (C.radial.comp (continuous_const.mul continuous_fst)).continuousAt
  have hm : ContinuousAt C.v (C.R (z.1⁻¹*z.1)) := by
    rw [inv_mul_cancel,map_one]
    exact C.retract.continuousAt
  apply ((h z.1).continuous.continuousAt.comp
    ((hm.comp (f := fun w : K × ℝ ↦ C.R (z.1⁻¹*w.1)) hs).prodMk_nhds
      continuous_snd.continuousAt)).congr_of_eventuallyEq
  filter_upwards [ht.eventually C.near] with w hw
  simp only [Function.comp_apply,hw,mul_inv_cancel_left]

end Joint
end Directional

end BMSZ.Theory.GoodIntegral
