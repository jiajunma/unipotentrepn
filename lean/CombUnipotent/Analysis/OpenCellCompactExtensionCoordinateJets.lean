import CombUnipotent.Analysis.OpenCellCompactExtensionRegularity

/-! # Smooth coordinate functions admit continuous invariant jets -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (ℝ → H)}
  {u : E → H}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : H → ℂ}
open Asymptotics
variable [CompleteSpace E] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {R : H →* A}

/-- Ordinary smoothness on every left translate of a product chart. -/
def ordinary (u : E → H) : Set C(H,ℂ) :=
  {f | ∀ y, ContDiff ℝ ∞ (fun z ↦ f (y*u z))}

variable {v : A → E}
  (hv : ContDiffAt ℝ ∞ v 1)
  (he : ∀ᶠ h in 𝓝 1, u (v (R h)) = h)
  (hf : ∀ y, ContDiff ℝ ∞ (fun z ↦ f (y*u z)))

include hv he hf
omit [CompleteSpace E] in
theorem ordinary_continuous (hR : Continuous R) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  have ht : Tendsto (fun h ↦ y⁻¹*h) (𝓝 y) (𝓝 1) :=
    (continuous_const.mul continuous_id').tendsto' _ _ (inv_mul_cancel y)
  have hs : ContinuousAt (fun h ↦ R (y⁻¹*h)) y := hR.continuousAt.comp
    (continuous_const.mul continuous_id').continuousAt
  have hm : ContinuousAt v (R (y⁻¹*y)) := by rw [inv_mul_cancel,map_one]; exact hv.continuousAt
  apply ((hf y).continuous.continuousAt.comp (hm.comp (f := fun h ↦ R (y⁻¹*h)) hs)).congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with h hh
  simp only [Function.comp_apply,hh,mul_inv_cancel_left]

omit [CompleteSpace E] in
theorem ordinary_in_matrix {x : X → H} (hx : Continuous x)
    (hd : ContDiff ℝ ∞ (R ∘ x)) : ContDiff ℝ ∞ (f ∘ x) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let y := x z
  have ht : Tendsto (fun w ↦ y⁻¹*x w) (𝓝 z) (𝓝 1) :=
    (continuous_const.mul hx).tendsto' _ _ (inv_mul_cancel y)
  have hs : ContDiff ℝ ∞ (fun w ↦ R (y⁻¹*x w)) := by
    simp_rw [map_mul]
    exact contDiff_const.mul hd
  have hm : ContDiffAt ℝ ∞ v (R (y⁻¹*x z)) := by
    rw [show y⁻¹*x z = 1 from inv_mul_cancel y,map_one]; exact hv
  apply ((hf y).contDiffAt.comp z (hm.comp z hs.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with w hw
  simp only [Function.comp_apply,hw,mul_inv_cancel_left]

omit [CompleteSpace E] in
theorem ordinary_order (hR : Continuous R) (hu : Continuous u)
    (hs : ContDiff ℝ ∞ (R ∘ u)) (hd : ∀ d ∈ V, Direction d)
    (ht : ∀ d ∈ V, ContDiff ℝ ∞ (R ∘ d)) (n : ℕ) : order V f n := by
  induction n generalizing f with
  | zero => exact ordinary_continuous hv he hf hR
  | succ n ih =>
    refine ⟨ordinary_continuous hv he hf hR,fun d h ↦ ?_⟩
    let g (y : H) := deriv (fun t ↦ f (y*d t)) 0
    have hg (y : H) : ContDiff ℝ ∞ (fun z ↦ g (y*u z)) := by
      let F (z : E × ℝ) := y*u z.1*d z.2
      have hc : Continuous F :=
        (continuous_const.mul (hu.comp continuous_fst)).mul ((hd _ h).cont.comp continuous_snd)
      have hm : ContDiff ℝ ∞ (R ∘ F) := by
        simp only [F,Function.comp_def,map_mul]
        exact (contDiff_const.mul (hs.comp contDiff_fst)).mul ((ht _ h).comp contDiff_snd)
      have ha := ordinary_in_matrix hv he hf hc hm
      have hb := ha.fderiv_apply (f := fun z t ↦ f (y*u z*d t))
        (g := fun _ ↦ (0:ℝ)) (k := fun _ ↦ (1:ℝ))
        (n := ∞) contDiff_const contDiff_const (by simp)
      exact hb
    refine ⟨g,ih hg,fun y ↦ ?_⟩
    have hm : ContDiff ℝ ∞ (R ∘ fun t ↦ y*d t) := by
      simp only [Function.comp_def,map_mul]
      exact contDiff_const.mul (ht _ h)
    have hh := ordinary_in_matrix hv he hf (continuous_const.mul (hd _ h).cont) hm
    exact (hh.differentiable (by simp) 0).hasDerivAt

end Extension
end Compact
end BMSZ.Analysis.OpenCell
