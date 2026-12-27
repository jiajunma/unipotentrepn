import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzSource

/-! # Constructing the continuous linear evaluations on the scalar quotient -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S D L F T J : Type*} [Group H] [TopologicalSpace H] [Group S] [MeasurableSpace S]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} {η : S →* H} {ds : Measure S} {θ : S → ℂ}
  {q : J → T → H} {v : F → H → ℂ}

namespace Source
variable (Z : Source L B η ds θ q v)

variable [IsTopologicalGroup H] [TopologicalSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds] [SFinite ds]
  [ContinuousSMul ℂ L] [CompleteSpace L] [FirstCountableTopology L]
  [ContinuousSMul ℂ F] [CompleteSpace F] [FirstCountableTopology F] [T2Space F]

include Z in
theorem points (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ) :
    ∃ ev : H → F →L[ℂ] ℂ, ∀ y f, ev y f = v f y := by
  obtain ⟨k,hk⟩ := subgroup (ds := ds) hp he
  have := frechet_baire F
  have := frechet_baire L
  have hq := (open_of_surjective Z.map Z.onto).isQuotientMap Z.map.continuous Z.onto
  suffices ∀ y, ∃ e : F →L[ℂ] ℂ, ∀ f, e f = v f y by
    choose ev hev using this
    exact ⟨ev,hev⟩
  intro y
  let Φ (s : S) := θ s • Z.sample (y⁻¹ * η s)
  have hm (u : L) : AEStronglyMeasurable (fun s ↦ Φ s u) ds :=
    (hc.mul ((Z.continuous u).comp (continuous_const.mul he.continuous))).aestronglyMeasurable
  have hi (u : L) : Integrable (fun s ↦ θ s * Z.sample (y⁻¹ * η s) u) ds := by
    obtain ⟨C,hC⟩ := Z.weighted hθ y k u
    refine (hk.const_mul C).mono' (hm u) (Eventually.of_forall fun s ↦ ?_)
    rw [le_mul_inv_iff₀ (pow_pos (size_pos _ _) _),mul_comm]
    exact hC s
  have h₀ := continuous_integral Φ hm (fun s ↦ size B (η s)^k)
    (fun _ ↦ pow_pos (size_pos _ _) _) hk (Z.weighted hθ y k)
  have h₁ : Continuous (fun f ↦ v f y) :=
    hq.continuous_iff.mpr (h₀.congr (fun u ↦ (Z.formula u y).symm))
  let e : F →L[ℂ] ℂ := {
    toFun := fun f ↦ v f y
    map_add' := by
      intro f g
      obtain ⟨u,rfl⟩ := Z.onto f
      obtain ⟨w,rfl⟩ := Z.onto g
      rw [← map_add,Z.formula,Z.formula,Z.formula]
      simp_rw [map_add,mul_add]
      exact integral_add (hi u) (hi w)
    map_smul' := by
      intro c f
      obtain ⟨u,rfl⟩ := Z.onto f
      rw [← map_smul,Z.formula,Z.formula]
      simp_rw [map_smul,smul_eq_mul,mul_left_comm (θ _) c,integral_const_mul]
      rfl
    cont := h₁ }
  exact ⟨e,fun _ ↦ rfl⟩

end Source
end Packing
end BMSZ.Analysis.OpenCell.Induction
