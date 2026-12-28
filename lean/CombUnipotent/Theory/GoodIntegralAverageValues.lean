import CombUnipotent.Theory.GoodIntegralSupportSource

/-! # The averaging map to all scalar point values -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}
open MeasureTheory
variable {J T L D F S : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {q : J → T → G}
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [Group S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {M : G →* (D →L[ℝ] D)} {η : S →* G} {v : F → G → ℂ} {e : G → L →L[ℂ] ℂ}
  [TopologicalSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds]
  [SFinite ds] [IsUniformAddGroup L] [FirstCountableTopology L] [CompleteSpace L]
  (h : Full (size M) e) (hp : IsProperMap (graph M)) (he : IsProperMap η)
  (ht : Polynomial M η θ) (htc : Continuous θ)

include h ht in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ D] [IsUniformAddGroup L]
  [FirstCountableTopology L] [CompleteSpace L] [TopologicalSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S] in
theorem Full.bound_average (a : L) (y : G) (k : ℕ) :
    ∃ C : ℝ, ∀ s, size M (η s)^k * ‖θ s * e (y⁻¹ * η s) a‖ ≤ C := by
  obtain ⟨d,T,hT,ht'⟩ := ht
  obtain ⟨C,hC⟩ := ((h.rapid a).shift y⁻¹).decays (k+d)
  refine ⟨T*C,fun s ↦ ?_⟩
  have hs := size_pos M (η s)
  rw [norm_mul]
  calc
    _ ≤ size M (η s)^k * (T * size M (η s)^d * ‖e (y⁻¹ * η s) a‖) := by
      gcongr
      exact ht' s
    _ = T * (size M (η s)^(k+d) * ‖e (y⁻¹ * η s) a‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC (η s)) hT

include h hp he ht htc in
theorem Full.average_values :
    ∃ A : L →L[ℂ] G → ℂ, ∀ a y, A a y = ∫ s, θ s * e (y⁻¹ * η s) a ∂ds := by
  let : PolynormableSpace ℂ L := h.locally_convex
  have := frechet_baire L
  obtain ⟨k,hk⟩ := subgroup (ds := ds) hp he
  have point (y : G) :
      ∃ F : L →L[ℂ] ℂ, ∀ a, F a = ∫ s, θ s * e (y⁻¹ * η s) a ∂ds := by
    let Φ (s : S) := θ s • e (y⁻¹ * η s)
    have hm (a : L) : AEStronglyMeasurable (fun s ↦ Φ s a) ds :=
      (htc.mul ((h.rapid a).continuous.comp
        (continuous_const.mul he.continuous))).aestronglyMeasurable
    have hi (a : L) : Integrable (fun s ↦ Φ s a) ds := by
      obtain ⟨C,hC⟩ := h.bound_average ht a y k
      refine (hk.const_mul C).mono' (hm a) (Eventually.of_forall fun s ↦ ?_)
      rw [le_mul_inv_iff₀ (pow_pos (size_pos _ _) _),mul_comm]
      exact hC s
    have hc := continuous_integral Φ hm (fun s ↦ size M (η s)^k)
      (fun _ ↦ pow_pos (size_pos _ _) _) hk (fun a ↦ h.bound_average ht a y k)
    let F : L →L[ℂ] ℂ := {
      toFun := fun a ↦ ∫ s, Φ s a ∂ds
      map_add' := fun a b ↦ by
        simp only [map_add]
        exact integral_add (hi a) (hi b)
      map_smul' := fun c a ↦ by
        simp only [map_smul,RingHom.id_apply]
        exact integral_smul c (fun s ↦ Φ s a)
      cont := hc }
    exact ⟨F,fun _ ↦ rfl⟩
  choose V hV using point
  exact ⟨ContinuousLinearMap.pi V,fun a y ↦ hV y a⟩

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
