import CombUnipotent.Theory.GoodIntegralSliceCocycle

/-! # Matrix smoothness of the transition along a parametrized family -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [T2Space G] [FiniteDimensional ℝ D] {T : Submodule ℝ (D →L[ℝ] D)}
  {θ : S →* ℂ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Section
variable (p : Section B S E)

theorem transition (n : Model (B.comp S.subtype) T) (hθ : Continuous θ)
    (i : G) {a : X → G} {x : X} (ha : ContinuousAt a x)
    (hb : ContDiffAt ℝ ∞ (graph B ∘ a) x) (hx : pr S (a x) ∈ p.domain i) :
    ContDiffAt ℝ ∞ (fun t ↦ multiplier θ (a t) (p.lift i (p.z i (pr S (a t))))) x := by
  let y (t : X) := p.z i (pr S (a t))
  let g (t : X) := a t * (p.lift i (y t))⁻¹
  have hy : ContDiffAt ℝ ∞ y x := p.regular i ha hb.fst hx
  have hg : ContinuousAt g x :=
    ha.mul (((p.lift_continuous i).continuousAt.comp hy.continuousAt).inv)
  have hf : ContDiffAt ℝ ∞ (B ∘ g) x := by
    simp only [g,Function.comp_def,map_mul]
    exact hb.fst.mul ((p.lift_smooth i).snd.contDiffAt.comp x hy)
  have hs : ∀ᶠ t in 𝓝 x, g t ∈ S := by
    filter_upwards [(pr_continuous.continuousAt.comp ha).eventually
      ((p.open_domain i).mem_nhds hx)] with t ht
    exact pr_eq.mp (p.target i _ ht).symm
  obtain ⟨f,hf',he⟩ := local_multiplier n hθ hs.self_of_nhds
  apply (hf'.comp x hf).congr_of_eventuallyEq
  filter_upwards [hs,hg.tendsto.eventually he] with t ht he'
  rw [multiplier,dite_eq_left ht]
  exact he' ht

end Section

end Slice

end BMSZ.Theory.GoodIntegral.Directional
