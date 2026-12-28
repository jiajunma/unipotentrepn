import CombUnipotent.Theory.WavefrontStabilizerShift

/-! # Measurable families of plane integrals and their changes of variables -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical NNReal ENNReal

variable {K Y R T : Type} [MeasurableSpace K] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace T]
    {F : K → Y → R → T} {f : T → ℝ≥0∞}
    {μ : Measure Y} {ν : Measure R}

theorem measurable_at_plane
    (h : Measurable fun p : K × Y × R ↦ F p.1 p.2.1 p.2.2) (k : K) :
    Measurable fun p : Y × R ↦ F k p.1 p.2 :=
  h.comp ((measurable_const (a := k)).prodMk measurable_id)

theorem measurable_plane_averages [SFinite μ] [SFinite ν]
    (h : Measurable fun p : K × Y × R ↦ F p.1 p.2.1 p.2.2) (hf : Measurable f) :
    Measurable fun k ↦ ∫⁻ y, ∫⁻ r, f (F k y r) ∂ν ∂μ := by
  have ha : Measurable (fun p : (K × Y) × R ↦ (p.1.1,p.1.2,p.2)) := by fun_prop
  have h' : Measurable (fun p : (K × Y) × R ↦ f (F p.1.1 p.1.2 p.2)) :=
    hf.comp (h.comp ha)
  exact h'.lintegral_prod_right'.lintegral_prod_right'

theorem average_linear_shift [AddGroup R] [MeasurableAdd₂ R] [ν.IsAddLeftInvariant]
    (h : Measurable fun p : K × Y × R ↦ F p.1 p.2.1 p.2.2) (hf : Measurable f)
    {l : R → R} (hl : Measurable l) (hm : ν.map l = ν)
    {k k' : K} {y y' : Y} {t : R} (he : ∀ r, F k y r = F k' y' (t + l r)) :
    (∫⁻ r, f (F k y r) ∂ν) = ∫⁻ r, f (F k' y' r) ∂ν := by
  let G := fun r ↦ f (F k' y' r)
  have h' : Measurable G := hf.comp ((measurable_at_plane (F := F) h k').comp
    ((measurable_const (a := y')).prodMk measurable_id))
  have h₁ := lintegral_map (h'.comp ((measurable_const (a := t)).add measurable_id)) hl (μ := ν)
  rw [hm] at h₁
  simp only [he]
  exact h₁.symm.trans (lintegral_add_left_eq_self G t)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
