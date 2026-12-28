import CombUnipotent.Theory.WavefrontStabilizerTonelli

/-! # Tonelli on a product restricted in the compact variable -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical NNReal ENNReal

variable {K Y R T : Type} [MeasurableSpace K] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace T]
    {F : K → Y → R → T} {f : T → ℝ≥0∞}
    {μ : Measure Y} {ν : Measure R}

theorem marked_tonelli [SFinite μ] [SFinite ν] {dk : Measure K} [SFinite dk]
    (e : K × R ≃ᵐ T) {S : Set K} {A : Set (Y × T)} (hS : MeasurableSet S)
    (hA : MeasurableSet A) (ha : ∀ k y r, (y,e (k,r)) ∈ A ↔ k ∈ S)
    {F : Y × T → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p in A, F p ∂μ.prod ((dk.prod ν).map e)) =
      ∫⁻ k in S, ∫⁻ y, ∫⁻ r, F (y,e (k,r)) ∂ν ∂μ ∂dk := by
  let L := A.indicator F
  have hl : Measurable L := hf.indicator hA
  have hg : Measurable (fun t ↦ ∫⁻ y, L (y,t) ∂μ) := hl.lintegral_prod_left'
  rw [← lintegral_indicator hA,lintegral_prod_symm _ hl.aemeasurable,
    lintegral_map hg e.measurable,
    lintegral_prod (fun a : K × R ↦ ∫⁻ y, L (y,e a) ∂μ) (hg.comp e.measurable).aemeasurable,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro k
  by_cases hk : k ∈ S
  · rw [Set.indicator_of_mem hk]
    have he : Measurable fun p : R × Y ↦ (p.2,e (k,p.1)) :=
      measurable_snd.prodMk (e.measurable.comp (measurable_const.prodMk measurable_fst))
    have h := lintegral_lintegral_swap
      (f := fun r y ↦ L (y,e (k,r))) (μ := ν) (ν := μ) (hl.comp he).aemeasurable
    refine h.trans ?_
    exact lintegral_congr fun y ↦ lintegral_congr fun r ↦
      Set.indicator_of_mem ((ha k y r).mpr hk) F
  rw [Set.indicator_of_notMem hk]
  have h (r : R) (y : Y) : L (y,e (k,r)) = 0 :=
    Set.indicator_of_notMem (by rwa [ha]) _
  change (∫⁻ r, ∫⁻ y, L (y,e (k,r)) ∂μ ∂ν) = _
  simp only [h,lintegral_zero]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
