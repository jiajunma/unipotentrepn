import CombUnipotent.Theory.WavefrontKKSCompare
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # An ambient differentiable inverse on a full-rank chart -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem parameter_read [CompleteSpace E] {φ : E → F} (P : F →L[ℝ] H)
    (A : E ≃L[ℝ] H) (hφ : ContDiff ℝ 1 φ)
    (hd : HasFDerivAt (P ∘ φ) A.toContinuousLinearMap 0) :
    ∃ r : F → E, ContDiffAt ℝ 1 r (φ 0) ∧ ∀ᶠ x in 𝓝 0, r (φ x) = x := by
  have hc : ContDiffAt ℝ 1 (P ∘ φ) 0 := (P.contDiff.comp hφ).contDiffAt
  let e := hc.toOpenPartialHomeomorph (P ∘ φ) hd one_ne_zero
  refine ⟨hc.localInverse hd one_ne_zero ∘ P,?_,?_⟩
  · have hf : ContDiffAt ℝ 1 (hc.localInverse hd one_ne_zero) (P (φ 0)) :=
      hc.to_localInverse hd one_ne_zero
    exact hf.comp (φ 0) P.contDiff.contDiffAt
  filter_upwards [e.open_source.mem_nhds (hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero)]
    with x hx
  exact e.left_inv hx

theorem parameter_chart [CompleteSpace E] {φ : E → F} (P : F →L[ℝ] H)
    (A : E ≃L[ℝ] H) (hφ : ContDiff ℝ 1 φ)
    (hd : HasFDerivAt (P ∘ φ) A.toContinuousLinearMap 0) {O U : Set F}
    (ho : ∀ x, φ x ∈ O) (hu : IsOpen U) (hx : φ 0 ∈ U) (hp : Set.InjOn P (U ∩ O))
    {W : Set E} (hw : W ∈ 𝓝 0) :
    ∃ (S : Set E) (T : Set F) (r : F → E), IsOpen S ∧ IsOpen T ∧ φ 0 ∈ T ∧ S ⊆ W ∧
      φ '' S = T ∩ O ∧ (∀ y ∈ T, DifferentiableAt ℝ r y) ∧ Set.LeftInvOn r φ S := by
  obtain ⟨r,hr,he⟩ := parameter_read P A hφ hd
  obtain ⟨D,hD,hd',hm⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hw he) (hφ.continuous.continuousAt.preimage_mem_nhds (hu.mem_nhds hx)))
  have hf := (P.contDiff.comp hφ).contDiffAt.hasStrictFDerivAt hd one_ne_zero
  have hi : (P ∘ φ) '' D ∈ 𝓝 (P (φ 0)) := by
    change _ ∈ 𝓝 ((P ∘ φ) 0)
    rw [← hf.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hd'.mem_nhds hm)
  obtain ⟨T,hT,ht,hn⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (P.continuous.continuousAt.preimage_mem_nhds hi) (hu.mem_nhds hx))
    (hr.eventually (by simp)))
  refine ⟨D ∩ φ ⁻¹' T,T,r,hd'.inter (ht.preimage hφ.continuous),ht,hn,
    fun _ hy ↦ (hD hy.1).1.1,?_,fun _ hy ↦ (hT hy).2.differentiableAt one_ne_zero,
    fun _ hy ↦ (hD hy.1).1.2⟩
  ext y
  constructor
  · rintro ⟨x,hx',rfl⟩
    exact ⟨hx'.2,ho x⟩
  rintro ⟨hy,hy'⟩
  obtain ⟨x,hx',he'⟩ := (hT hy).1.1
  have e : φ x = y := hp ⟨(hD hx').2,ho x⟩ ⟨(hT hy).1.2,hy'⟩ he'
  exact ⟨x,⟨hx',show φ x ∈ T from e.symm ▸ hy⟩,e⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
