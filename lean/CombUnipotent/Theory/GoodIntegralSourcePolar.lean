import CombUnipotent.Theory.GoodIntegralSourceTests

/-! # Uniformity over the polar of each continuous seminorm -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Operator

variable {X K Λ : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Λ] [DiscreteTopology Λ]

theorem uniform_bound {E : Type} [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ E) (u : X → K → E)
    (l : Λ → E →ₗ[ℂ] ℂ) (hl : ∀ i y, ‖l i y‖ ≤ p y)
    (h : ∀ a : E →ₗ[ℂ] ℂ, ∀ C : ℝ, (∀ y, ‖a y‖ ≤ C * p y) →
      ∃ v : X → C(K,ℂ), ContDiff ℝ ∞ v ∧ ∀ x k, v x k = a (u x k)) :
    ∃ v : X → Λ →ᵇ C(K,ℂ), ContDiff ℝ ∞ v ∧ ∀ x i k, v x i k = l i (u x k) := by
  let := p.toSeminormedAddCommGroup
  let : NormedSpace ℂ E := { norm_smul_le := fun a y ↦ le_of_eq (map_smul_eq_mul p a y) }
  let L (i : Λ) : E →L[ℂ] ℂ :=
    (l i).mkContinuous 1 (fun y ↦ by rw [one_mul]; exact hl i y)
  have hn (i) : ‖L i‖ ≤ 1 :=
    (L i).opNorm_le_bound zero_le_one (fun y ↦ by rw [one_mul]; exact hl i y)
  exact uniform_dual u L hn fun a ↦ h a.toLinearMap ‖a‖ a.le_opNorm

end Directional.Operator

open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional

variable {H S I Y₀ V : Type} [Group H] [TopologicalSpace H] [Group S]
  [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}

variable {D F L T J : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} [MeasurableSpace S] {ds : Measure S}
  {q : J → T → H} {v : F → H → ℂ}

variable {G E W : Type} [Group G]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

theorem smooth_section [IsUniformAddGroup E]
    (h : ∀ (w : W) (l : E →L[ℂ] ℂ), WordSmooth (fun y ↦ l (M.fib.ev y w))) :
    Profile.SmoothSection M := by
  intro w p hp X _ _ _ K _ _ u hu
  let : DiscreteTopology (Profile.Polar p) := ⟨rfl⟩
  apply Operator.uniform_bound p (fun x k ↦ M.fib.ev (u x k) w)
    (fun i : Profile.Polar p ↦ i.ev.toLinearMap) (fun i ↦ i.bound)
  intro a C ha
  have hc : Continuous a := by
    apply continuous_of_continuousAt_zero a
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun y ↦ C * p y) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero,mul_zero] using (hp.tendsto 0).const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) ha hb
  exact h w ⟨a,hc⟩ X K u hu

end Directional

end BMSZ.Theory.GoodIntegral
