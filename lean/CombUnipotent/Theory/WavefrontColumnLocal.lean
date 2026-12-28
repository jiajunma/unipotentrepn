import CombUnipotent.Theory.WavefrontColumnRule

/-! # The local Harish-Chandra input and its order-zero estimate -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (D : CharacterSpace G) (π : Action G)

/-- Local integrability of the ordinary character distribution. -/
def Regular : Prop :=
  ∃ Θ : G → ℂ, LocallyIntegrable Θ μ ∧ ∀ f : D.test, Integrable (fun g ↦ f.val g * Θ g) μ ∧
    D.trace π f = ∫ g, f.val g * Θ g ∂μ

/-- The order-zero consequence of local integrability. -/
def OrderZero {X : Type} [TopologicalSpace X] {V : Submodule ℂ (X → ℂ)}
    (T : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ S : Set X, IsCompact S → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : V) (B : ℝ), 0 ≤ B → Function.support f.val ⊆ S →
      (∀ x, ‖f.val x‖ ≤ B) → ‖T f‖ ≤ B * M

theorem Regular.bound [T2Space G] [OpensMeasurableSpace G] (h : Regular μ D π) :
    OrderZero (D.trace π) := by
  obtain ⟨Θ,hΘ,e⟩ := h
  intro S hS
  let a := S.indicator (fun x ↦ ‖Θ x‖)
  have ha : Integrable a μ := by
    rw [integrable_indicator_iff hS.measurableSet]
    exact (hΘ.integrableOn_isCompact hS).norm
  refine ⟨∫ x, a x ∂μ,integral_nonneg (fun x ↦ Set.indicator_nonneg
    (fun _ _ ↦ norm_nonneg _) _),fun f B _ hs hb ↦ ?_⟩
  rw [(e f).2,← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.const_mul B)
  exact Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ S
    · rw [norm_mul,show a x = ‖Θ x‖ from Set.indicator_of_mem hx _]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    have hz : f.val x = 0 := by by_contra hn; exact hx (hs hn)
    rw [hz,zero_mul,norm_zero,show a x = 0 from Set.indicator_of_notMem hx _,mul_zero]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
