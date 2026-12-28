import CombUnipotent.Theory.GoodIntegralSliceBall
import CombUnipotent.Theory.GoodIntegralSliceGerm

/-! # Smooth transverse representatives over an entire Euclidean space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Representatives near the identity coset, parametrized by the entire
Euclidean space. The ambient inverse is needed only near their values. -/
structure Section (B : G →* (D →L[ℝ] D)) (S : Subgroup G) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  u : E → G
  v : (D →L[ℝ] D) → E
  covers_one : ∃ x, u x = 1
  cont : Continuous u
  smooth : ContDiff ℝ ∞ (graph B ∘ u)
  unique : ∀ x y, u x * (u y)⁻¹ ∈ S → x = y
  inverse : ∀ x, v (B (u x)) = x
  coordinates : ∀ x, ContDiffAt ℝ ∞ v (B (u x))
  nearby : ∀ x, ∀ᶠ g in 𝓝 (u x), g * (u (v (B g)))⁻¹ ∈ S

open Metric

theorem Factorization.section_exists (p : Factorization B S F E) (hb : Continuous B) :
    Nonempty (Section B S E) := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp p.separate
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hU hW) (p.germ hb))
  obtain ⟨f,j,hf,fr,hj,hi⟩ := Slice.ball (E := E) hr
  have hm (x : E) : f x ∈ Metric.ball 0 r := by simpa using fr x
  have he (x : E) := ha (hm x)
  have h₀ : ‖(0 : E)‖ < r := by simpa using hr
  refine ⟨⟨p.u ∘ f,j ∘ p.transverse,⟨j 0,?_⟩,p.u_continuous.comp hf.continuous,
    p.u_smooth.comp hf,fun x y hx ↦ ?_,fun x ↦ ?_,fun x ↦ ?_,fun x ↦ ?_⟩⟩
  · rw [Function.comp_apply,(hi _ h₀).1,p.u_zero]
  · exact (Function.LeftInverse.injective hj)
      (h (show (f x,f y) ∈ U ×ˢ W from ⟨(he x).1.1,(he y).1.2⟩) hx)
  · simp only [Function.comp_apply,(he x).2.1,hj]
  · have hc := (hi _ (fr x)).2
    rw [← (he x).2.1] at hc
    exact hc.comp _ (he x).2.2.1
  · have ht := ((he x).2.2.1.continuousAt.comp (hb.continuousAt (x := p.u (f x)))).tendsto
    have hN : Metric.ball (0 : E) r ∈ 𝓝 (p.transverse (B (p.u (f x)))) := by
      rw [(he x).2.1]
      exact isOpen_ball.mem_nhds (hm x)
    filter_upwards [(he x).2.2.2,ht hN] with g hg hg'
    have h' : ‖p.transverse (B g)‖ < r := by simpa using hg'
    simp only [Function.comp_apply,(hi _ h').1]
    exact hg

end Slice

end BMSZ.Theory.GoodIntegral.Directional
