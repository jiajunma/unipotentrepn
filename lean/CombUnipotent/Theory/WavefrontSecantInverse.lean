import CombUnipotent.Theory.WavefrontSecantLocal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Local orbit parameters from a projected inverse function theorem -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem parameter_inverse [CompleteSpace E] {φ : E → F} (P : F →L[ℝ] H)
    (A : E ≃L[ℝ] H) (hφ : Continuous φ)
    (hd : HasStrictFDerivAt (P ∘ φ) A.toContinuousLinearMap 0) {O U : Set F}
    (ho : ∀ x, φ x ∈ O) (hu : IsOpen U) (hx : φ 0 ∈ U) (hp : Set.InjOn P (U ∩ O)) :
    ∃ S : Set E, IsOpen S ∧ Set.InjOn φ S ∧ ∀ᶠ y in 𝓝 (φ 0), y ∈ O → y ∈ φ '' S := by
  let e := hd.toOpenPartialHomeomorph (P ∘ φ)
  let S := e.source ∩ φ ⁻¹' U
  have hs : IsOpen S := e.open_source.inter (hu.preimage hφ)
  have hm : (0 : E) ∈ S := ⟨hd.mem_toOpenPartialHomeomorph_source,hx⟩
  refine ⟨S,hs,?_,?_⟩
  · intro x hx' y hy' he
    exact e.injOn hx'.1 hy'.1 (congrArg P he)
  have hi : (P ∘ φ) '' S ∈ 𝓝 (P (φ 0)) := by
    change _ ∈ 𝓝 ((P ∘ φ) 0)
    rw [← hd.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hs.mem_nhds hm)
  filter_upwards [P.continuous.continuousAt.preimage_mem_nhds hi,
    hu.mem_nhds hx] with y hy hy' h
  obtain ⟨x,hx',he⟩ := hy
  exact ⟨x,hx',hp ⟨hx'.2,ho x⟩ ⟨hy',h⟩ he⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
