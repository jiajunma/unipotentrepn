import CombUnipotent.Theory.GoodIntegralInducedOrbit

/-! # Strong continuity from a matrix chart on the finite cover -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional.Profile

variable {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
open scoped ContDiff
open BoundedContinuousFunction

variable {G H E F : Type} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

namespace SmoothSection
variable {M} (h : SmoothSection M)
  {K : Type} [TopologicalSpace K] [CompactSpace K] {I : Type} (P : I → Probe M K)
  (hr : ∀ g y, M.b g y = y * g)
  (ht : WithSeminorms (fun i ↦ h.norm (P i)))

variable [IsTopologicalGroup H] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {u : V → H}
  {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {T : H →* B}

include hr ht in
theorem orbit (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame T u) (hc : Continuous T) (w : W) :
    Continuous (fun g ↦ M.R g w) := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨v,_,hv',he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
  have hp : ContinuousAt (fun g ↦ M.R g w) 1 := by
    have h₀ : ContinuousAt (fun g ↦ v (T g)) 1 :=
      (show ContinuousAt v (T 1) from by rw [map_one]; exact hv'.continuousAt).comp hc.continuousAt
    apply ((h.in_chart P hr ht hu w).continuousAt.comp h₀).congr
    filter_upwards [he] with g hg
    simp only [Function.comp_apply,hg]
  rw [continuous_iff_continuousAt]
  intro g
  have h₁ : ContinuousAt (fun y ↦ M.R (g⁻¹ * y) w) g :=
    (show ContinuousAt (fun y ↦ M.R y w) (g⁻¹ * g) from by rw [inv_mul_cancel]; exact hp).comp
      (continuous_const.mul continuous_id).continuousAt
  apply ((M.R g).continuous.continuousAt.comp h₁).congr
  exact Eventually.of_forall fun y ↦ by
    change (M.R g * M.R (g⁻¹ * y)) w = M.R y w
    rw [← map_mul,mul_inv_cancel_left]

end SmoothSection
end Directional.Profile
end BMSZ.Theory.GoodIntegral
