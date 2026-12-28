import CombUnipotent.Theory.GoodIntegralSourceLocal

/-! # The integrable character weight in the subgroup average -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional

variable {H S I Y₀ V : Type} [Group H] [TopologicalSpace H] [Group S]
  [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}
open BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {B : H →* (D →L[ℝ] D)} [TopologicalSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] {ds : Measure S}

theorem weighted_character [MeasurableMul S] [FiniteDimensional ℝ D]
    [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds] [SFinite ds]
    (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ) :
    ∃ n : ℕ, Integrable (fun s ↦ θ s / (size B (η s) : ℂ) ^ n) ds := by
  obtain ⟨k,hk⟩ := subgroup (ds := ds) hp he
  obtain ⟨d,C,_,hC⟩ := hθ
  have hn (s) : (size B (η s) : ℂ) ^ (d + k) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (size_pos _ _).ne')
  have ha := hc.div (((size_continuous hp).comp he.continuous).ofReal.pow (d+k)) hn
  refine ⟨d+k,(hk.const_mul C).mono' ha.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)⟩
  have h := size_pos B (η s)
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg h.le,pow_add,
    div_le_iff₀ (by positivity)]
  exact (hC s).trans_eq (by field_simp)

variable [SecondCountableTopology S] {w : S → ℂ} {K : Type} [TopologicalSpace K]
  [CompactSpace K]

omit [Group H] [Group S] in
theorem compact_average {e : S → H} (he : Continuous e) (hw : Integrable w ds) :
    ∃ A : (H →ᵇ C(K,ℂ)) →L[ℂ] C(K,ℂ),
      ∀ f k, A f k = ∫ s, w s * f (e s) k ∂ds := by
  let F (f : H →ᵇ C(K,ℂ)) (s : S) := w s • f (e s)
  have hb (f : H →ᵇ C(K,ℂ)) : ∀ᵐ s ∂ds, ‖F f s‖ ≤ ‖w s‖ * ‖f‖ :=
    Eventually.of_forall fun s ↦ by
      unfold F
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  have hi (f : H →ᵇ C(K,ℂ)) : Integrable (F f) ds :=
    (hw.norm.mul_const ‖f‖).mono'
      (hw.aestronglyMeasurable.smul (f.continuous.comp he).aestronglyMeasurable) (hb f)
  let T : (H →ᵇ C(K,ℂ)) →ₗ[ℂ] C(K,ℂ) := {
    toFun := fun f ↦ ∫ s, F f s ∂ds
    map_add' := fun f g ↦ by
      rw [← integral_add (hi f) (hi g)]
      simp only [F,add_apply,smul_add]
    map_smul' := fun a f ↦ by
      simp only [RingHom.id_apply,F,smul_apply,smul_comm (w _) a,integral_smul] }
  have ht (f : H →ᵇ C(K,ℂ)) : ‖T f‖ ≤ (∫ s, ‖w s‖ ∂ds) * ‖f‖ := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hw.norm.mul_const ‖f‖) (hb f)
  refine ⟨T.mkContinuous _ ht,fun f k ↦ ?_⟩
  exact ((ContinuousMap.evalCLM ℂ k).integral_comp_comm (hi f)).symm

end Directional

end BMSZ.Theory.GoodIntegral
