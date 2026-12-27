import CombUnipotent.Theory.InducedUnitaryTensor
import CombUnipotent.Analysis.PositiveHilbertTensor

/-! # From the projective tensor topology to the Hilbert tensor product -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open Analysis UniformSpace Analysis.Positive
open scoped TensorProduct InnerProductSpace

namespace HilbertMap

variable {G H : Type} [Group G] [Group H] {X : Theory.Action G} {Y : Theory.Action H}
  (U : HilbertMap X) (V : HilbertMap Y)

def elementary : Projective X.V Y.V →ₗ[ℂ] HilbertTensor.Space U.E V.E :=
  Completion.toComplₗᵢ.toLinearMap.comp
    (TensorProduct.map U.embed.toLinearMap V.embed.toLinearMap)

theorem elementary_pure (x : X.V) (y : Y.V) :
    U.elementary V (Projective.elementary x y) =
      HilbertTensor.includeVector (U.embed x) (V.embed y) := rfl

def gauge : Seminorm ℂ X.V := (normSeminorm ℂ U.E).comp U.embed.toLinearMap

theorem continuous_gauge : Continuous U.gauge := U.embed.continuous.norm

theorem elementary_norm (x : X.V) (y : Y.V) :
    ‖U.elementary V (Projective.elementary x y)‖ = U.gauge x * V.gauge y :=
  (Completion.norm_coe (U.embed x ⊗ₜ[ℂ] V.embed y)).trans (TensorProduct.norm_tmul ..)

theorem continuous_elementary : Continuous (U.elementary V) := by
  let p := (normSeminorm ℂ _).comp (U.elementary V)
  have hp : Continuous p := Seminorm.continuous_of_le
    (Projective.continuous_projective U.continuous_gauge V.continuous_gauge)
      (Projective.le_gauge fun x y ↦ (U.elementary_norm V x y).le)
  refine continuous_iff_continuousAt.mpr fun z ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [← map_sub]
  have h : Continuous (fun w ↦ p (w-z)) := hp.comp (continuous_id.sub continuous_const)
  have h' := h.tendsto z
  rw [sub_self,map_zero] at h'
  exact h'

def project : CompletedTensor X.V Y.V →L[ℂ] HilbertTensor.Space U.E V.E :=
  (show Projective X.V Y.V →L[ℂ] HilbertTensor.Space U.E V.E from
    ⟨U.elementary V,U.continuous_elementary V⟩).fromCompletion

theorem project_pure (x : X.V) (y : Y.V) :
    U.project V (pureTensor x y) = HilbertTensor.includeVector (U.embed x) (V.embed y) :=
  (ContinuousLinearMap.fromCompletion_apply_coe
    (show Projective X.V Y.V →L[ℂ] HilbertTensor.Space U.E V.E from
      ⟨U.elementary V,U.continuous_elementary V⟩) (Projective.elementary x y)).trans
    (U.elementary_pure V x y)

theorem project_inner (x u : X.V) (y v : Y.V) :
    ⟪U.project V (pureTensor x y),U.project V (pureTensor u v)⟫_ℂ =
      ⟪U.embed x,U.embed u⟫_ℂ * ⟪V.embed y,V.embed v⟫_ℂ := by
  rw [project_pure,project_pure]
  exact (Completion.inner_coe (𝕜 := ℂ) (U.embed x ⊗ₜ[ℂ] V.embed y)
    (U.embed u ⊗ₜ[ℂ] V.embed v)).trans (TensorProduct.inner_tmul ..)

theorem project_nonzero {x : X.V} {y : Y.V} (hx : U.embed x ≠ 0) (hy : V.embed y ≠ 0) :
    U.project V (pureTensor x y) ≠ 0 := by
  rw [project_pure]
  apply norm_ne_zero_iff.mp
  rw [← elementary_pure,elementary_norm]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)

end HilbertMap

end BMSZ.Theory.InducedUnitary
