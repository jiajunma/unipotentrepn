import CombUnipotent.Analysis.CHHHolder

/-!
# Mixed integrated coefficients in the CHH argument

A fixed left vector and test function give a constant independent of the
varying support and right test function.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

variable {G Q : Type*} [Group G] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem chh_translate (τ : Action G Q) (u v : Q) (y x : G) :
    ⟪τ y u,τ x v⟫_ℂ = coeff τ u v (y⁻¹ * x) := by
  rw [coeff,← (τ y).inner_map_map u (τ (y⁻¹ * x) v)]
  have he : τ y (τ (y⁻¹ * x) v) = τ x v := by
    change (τ y * τ (y⁻¹ * x)) v = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [he]

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] (dg : Measure G) [dg.IsHaarMeasure]
  {τ : Action G Q} (hτ : ∀ v, Continuous fun g ↦ τ g v) (u v : Q)
  {p : ℝ} {D : Set G} {F f : G → ℂ}

include hτ in
omit [IsTopologicalGroup G] [T2Space G] in
theorem chh_integrable (hF : Continuous F ∧ HasCompactSupport F) :
    Integrable (fun y ↦ F y • τ y u) dg :=
  (hF.1.smul (hτ u)).integrable_of_hasCompactSupport
    (hF.2.smul_right (f' := fun y ↦ τ y u))

variable [CompleteSpace Q]

include hτ in
theorem chh_inner (hp : 2 < p)
    (hi : Integrable (fun x ↦ ‖coeff τ u v x‖ ^ p) dg)
    (hF : Continuous F ∧ HasCompactSupport F) (hD : IsCompact D)
    (hf : Continuous f) (hs : Function.support f ⊆ D) :
    ‖⟪∫ y, F y • τ y u ∂dg, ∫ x, f x • τ x v ∂dg⟫_ℂ‖ ≤
      (∫ y, ‖F y‖ ∂dg) * (Real.sqrt (energy dg f) * (dg.real D) ^ (1/2 - 1/p) *
        (∫ x, ‖coeff τ u v x‖ ^ p ∂dg) ^ (1/p)) := by
  have hh := chh_integrable dg hτ v ⟨hf,.of_support_subset_isCompact hD hs⟩
  have hc : Continuous (coeff τ u v) := continuous_const.inner (hτ v)
  rw [← regular_inner_left dg (chh_integrable dg hτ u hF),← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hF.1.integrable_of_hasCompactSupport hF.2).norm.mul_const _) ?_
  filter_upwards with y
  rw [inner_smul_left,norm_mul,starRingEnd_apply,norm_star,← integral_inner hh]
  simp only [inner_smul_right,chh_translate]
  exact mul_le_mul_of_nonneg_left (chh_scalar dg hp hc hi hD hf hs y) (norm_nonneg _)

include hτ in
theorem chh_holder (hp : 2 < p)
    (hi : Integrable (fun x ↦ ‖coeff τ u v x‖ ^ p) dg)
    (hF : Continuous F ∧ HasCompactSupport F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ D : Set G, IsCompact D → ∀ f : G → ℂ,
      Continuous f → Function.support f ⊆ D →
      ‖⟪∫ y, F y • τ y u ∂dg, ∫ x, f x • τ x v ∂dg⟫_ℂ‖ ≤
        A * Real.sqrt (energy dg f) * (dg.real D) ^ (1/2 - 1/p) := by
  have h₀ : 0 ≤ ∫ x, ‖coeff τ u v x‖ ^ p ∂dg :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨(∫ y, ‖F y‖ ∂dg) * (∫ x, ‖coeff τ u v x‖ ^ p ∂dg) ^ (1/p),
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.rpow_nonneg h₀ _),?_⟩
  intro D hD f hf hs
  exact (chh_inner dg hτ u v hp hi hF hD hf hs).trans_eq (by ring)

end BMSZ.Analysis.Positive
