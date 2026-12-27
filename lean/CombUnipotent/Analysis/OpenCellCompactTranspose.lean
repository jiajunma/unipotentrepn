import CombUnipotent.Analysis.OpenCellCompactPresent

/-! # Finite rank on the opposite side of a compact pairing -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K H U V : Type*} [Group K] [Group H]
  [TopologicalSpace K] [MeasurableSpace K]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {i : K →* H} {dk : Measure K}
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V} {B : Pairing U V}

theorem flip_paired (b : QuotientDual.Paired π σ B) :
    QuotientDual.Paired σ π B.flip := by
  refine ⟨b.continuous.comp continuous_swap,b.right,b.left,fun h v u ↦ ?_⟩
  simpa only [LinearMap.flip_apply,inv_inv] using (b.adjoint h⁻¹ u v).symm

theorem admissible_opposite [ContinuousInv K] [MeasurableInv K] [dk.IsInvInvariant]
    (b : QuotientDual.Paired π σ B)
    (h : Admissible dk i π)
    (a : Accepts dk i σ {f | Continuous f}) :
    Admissible dk i σ := by
  intro κ hc hf
  obtain ⟨S,hS,hp⟩ := h _ (hc.comp continuous_inv) (inverse_kernel hf)
  choose p hpS he using hp
  let R : Module.Dual ℂ S →ₗ[ℂ] (U → ℂ) :=
    ⟨⟨fun L x ↦ L ⟨p x,hpS x⟩,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let J : V →ₗ[ℂ] (U → ℂ) :=
    ⟨⟨fun v x ↦ B x v,fun v w ↦ funext fun x ↦ map_add (B x) v w⟩,
      fun c v ↦ funext fun x ↦ map_smul (B x) c v⟩
  let D := (LinearMap.range R).comap J
  have hD : FiniteDimensional ℂ D := by
    let A := (J.comp D.subtype).codRestrict (LinearMap.range R) (fun x ↦ x.prop)
    refine FiniteDimensional.of_injective A (fun x y e ↦ Subtype.ext (b.ext (fun z ↦ ?_)))
    exact congrArg (fun v : LinearMap.range R ↦ v.val z) e
  refine ⟨D,hD,fun v ↦ ?_⟩
  obtain ⟨w,hw⟩ := a _ (show Continuous fun k ↦ κ k⁻¹ from hc.comp continuous_inv) v
  refine ⟨w,?_,fun L ↦ ?_⟩
  · refine ⟨(B.flip v).comp S.subtype,funext fun x ↦ ?_⟩
    let P : U →L[ℂ] ℂ := ⟨B.flip v,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let Q : V →L[ℂ] ℂ := ⟨B x,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
    change P (p x) = Q w
    rw [he,hw]
    exact integral_congr_ae (Eventually.of_forall fun k ↦
      congrArg (κ k⁻¹ * ·) (b.adjoint (i k) x v).symm)
  · rw [hw]
    simpa only [Function.comp_apply,map_inv,inv_inv] using
      integral_inv_eq_self (fun k ↦ κ k * L (σ (i k)⁻¹ v)) dk

end Compact
end BMSZ.Analysis.OpenCell
