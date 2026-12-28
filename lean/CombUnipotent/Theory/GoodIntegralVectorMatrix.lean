import CombUnipotent.Theory.GoodIntegralVectorWeak

/-! # Matrix testing of vector-valued functions and their right derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}
  {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : H →* A} {u : V → H} {f : H → E}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)

/-- Smoothness after applying any continuous functional and pulling back
along a continuous map with smooth matrix entries. -/
def Regular (B : H →* A) (f : H → E) : Prop :=
  ∀ (l : E →L[ℂ] ℂ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X → H), Continuous x → ContDiff ℝ ∞ (B ∘ x) →
      ContDiff ℝ ∞ (fun t ↦ l (f (x t)))

include hu c hc in
omit [T2Space E] in
theorem Regular.continuous (h : Regular B f) : Continuous f := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨v,_,hv,he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
  rw [continuous_iff_continuousAt]
  intro y
  have hf : Continuous (fun z ↦ f (y * u z)) := by
    apply weak_continuous
    intro l
    have hB : ContDiff ℝ ∞ (fun z ↦ B (y * u z)) := by
      simp only [map_mul]
      exact contDiff_const.mul (word_regular hc hu)
    exact h l V _ (continuous_const.mul hu.continuous) hB
  have ht : Tendsto (fun g ↦ y⁻¹*g) (𝓝 y) (𝓝 1) :=
    (continuous_const.mul continuous_id').tendsto' _ _ (inv_mul_cancel _)
  have hs : ContinuousAt (fun g ↦ B (y⁻¹*g)) y := hc.continuousAt.comp
    (continuous_const.mul continuous_id').continuousAt
  have hm : ContinuousAt v (B (y⁻¹*y)) := by rw [inv_mul_cancel,map_one]; exact hv.continuousAt
  apply (hf.continuousAt.comp (hm.comp (f := fun g ↦ B (y⁻¹*g)) hs)).congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with g hg
  simp only [Function.comp_apply,hg,mul_inv_cancel_left]

include hc in
omit [T2Space E] in
theorem Regular.derivative [CompleteSpace E] (h : Regular B f) {d : ℝ → H}
    (hd : Direction d) :
    ∃ g : H → E, Regular B g ∧
      ∀ (l : E →L[ℂ] ℂ) y, HasDerivAt (fun t ↦ l (f (y*d t))) (l (g y)) 0 := by
  have hs (y) (l : E →L[ℂ] ℂ) : ContDiff ℝ ∞ (fun t ↦ l (f (y*d t))) := by
    refine h l ℝ _ (continuous_const.mul hd.cont) ?_
    simp only [Function.comp_def,map_mul]
    exact contDiff_const.mul (line_regular hc hd)
  choose g hg using fun y ↦ weak_derivative (v := fun t ↦ f (y*d t)) (hs y)
  refine ⟨g,?_,fun l y ↦ hg y l⟩
  intro l X _ _ x hx hB
  let F (z : X × ℝ) := x z.1 * d z.2
  have hp : Continuous F := (hx.comp continuous_fst).mul (hd.cont.comp continuous_snd)
  have hq : ContDiff ℝ ∞ (B ∘ F) := by
    simp only [F,Function.comp_def,map_mul]
    exact (hB.comp contDiff_fst).mul ((line_regular hc hd).comp contDiff_snd)
  have hu' := h l _ _ hp hq
  have ht := hu'.fderiv_apply (f := fun y t ↦ l (f (x y * d t)))
    (g := fun _ ↦ 0) (k := fun _ ↦ 1) (n := ∞)
    contDiff_const contDiff_const (by simp)
  have e : (fun z ↦ deriv (fun t ↦ l (f (x z * d t))) 0) = (fun z ↦ l (g (x z))) :=
    funext fun z ↦ (hg (x z) l).deriv
  rw [← e]
  exact ht

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
