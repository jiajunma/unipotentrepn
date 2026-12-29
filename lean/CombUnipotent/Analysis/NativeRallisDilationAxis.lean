import CombUnipotent.Analysis.NativeRallisDilationProjection
import CombUnipotent.Analysis.NativeRallisDilationSides
import CombUnipotent.Analysis.OpenCellCompactCayleyLift

/-! # Correcting a nearby compact element by the Cayley transform -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {T : K →* A} {S : Subgroup K} {L : A →L[ℝ] B} {V : Submodule ℝ A}

open Cayley

omit [CompactSpace K] [IsTopologicalGroup K] in
theorem chart_estimate (hT : Continuous T)
    (hr : ∀ᶠ k in 𝓝 (1:K), read (T k) ∈ V)
    (hs : ∀ᶠ x : V in 𝓝 0, L x.val = 0 → L (chart x.val) = 0) :
    ∃ (u : K → V) (C : ℝ), 0 ≤ C ∧ Tendsto u (𝓝 1) (𝓝 0) ∧
      ∀ᶠ k in 𝓝 1, L (chart (u k).val) = 0 ∧ ‖T k - chart (u k).val‖ ≤ C * ‖L (T k)‖ := by
  obtain ⟨p,c,hc,hp⟩ := transverse L (derivative V.subtypeL) hs
  obtain ⟨q,hq⟩ := projection V
  let a := q ∘ read ∘ T
  have ha : Tendsto a (𝓝 1) (𝓝 0) := by
    have he := (q.continuous.tendsto _).comp (read_cont.tendsto.comp (hT.tendsto' 1 1 (map_one _)))
    simpa only [a,map_one,read_one,map_zero,Function.comp_assoc] using he
  refine ⟨p ∘ a,c,hc,(p.continuous.tendsto' 0 0 (map_zero _)).comp ha,?_⟩
  have ht := hT.tendsto' 1 1 (map_one _)
  filter_upwards [hr,ht.eventually near_read,ha.eventually hp] with k hk hg hh
  have h : chart (a k).val = T k := by
    have hq' : a k = (⟨_,hk⟩ : V) := hq ⟨_,hk⟩
    rw [hq']
    exact hg.2
  change L (chart (p (a k)).val) = 0 ∧
    ‖chart (a k).val - chart (p (a k)).val‖ ≤ c * ‖L (chart (a k).val)‖ at hh
  rwa [h] at hh

variable [T1Space K]

theorem correct_local (hT : Continuous T) (hk : {k | T k = 1}.Finite)
    (hr : ∀ᶠ k in 𝓝 (1:K), read (T k) ∈ V)
    (hs : ∀ᶠ x : V in 𝓝 0, L x.val = 0 → L (chart x.val) = 0)
    (hi : ∀ᶠ x : V in 𝓝 0, chart x.val ∈ Set.range T)
    (he : ∀ k, k ∈ S ↔ L (T k) = 0) {U : Set K} (hU : U ∈ 𝓝 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in 𝓝 1, ∃ m : S,
      k*m.val ∈ U ∧ ‖T (k*m.val)-1‖ ≤ C * ‖L (T k)‖ := by
  obtain ⟨u,c,hc,hu,h⟩ := chart_estimate hT hr hs
  have h₀ : (chart ∘ V.subtypeL) 0 = 1 := by rw [Function.comp_apply,map_zero,chart_zero]
  obtain ⟨m,hm,hcm,hm'⟩ := germ hT.isClosedMap hk (chart ∘ V.subtypeL)
    (by rw [← h₀]; exact (derivative V.subtypeL).continuousAt.tendsto) hi h₀
  have ha : Tendsto (fun k ↦ k * (m (u k))⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [hm,inv_one,mul_one,Function.comp_def,id_eq] using
      (tendsto_id : Tendsto id (𝓝 (1:K)) (𝓝 1)).mul (hcm.tendsto.comp hu).inv
  obtain ⟨b,hb,hb'⟩ := matrix_max hT
  refine ⟨b*c,by positivity,?_⟩
  filter_upwards [h,hu.eventually hm',ha hU] with k h₁ h₂ h₃
  change T (m (u k)) = chart (u k).val at h₂
  have h₄ := h₁.2
  rw [← h₂] at h₄
  have hm₀ : m (u k) ∈ S := (he _).mpr (h₂.symm ▸ h₁.1)
  refine ⟨⟨_,S.inv_mem hm₀⟩,h₃,?_⟩
  let l := m (u k)
  change ‖T (k*l⁻¹)-1‖ ≤ _
  rw [show T (k*l⁻¹) - 1 = (T k - T l) * T l⁻¹ by
    rw [map_mul,sub_mul,← map_mul T l l⁻¹,mul_inv_cancel,map_one],mul_comm b c,mul_assoc]
  refine (norm_mul_le _ _).trans ((mul_le_mul h₄ (hb' _) (norm_nonneg _) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end BMSZ.Analysis.StarExact.Dilation
