import CombUnipotent.Theory.WavefrontBoundaryImage

/-! # The orbital change of variables with locally defined parameters -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {z : RealClasses C zs}
    {S : Set E} {φ : E → Chart V} {w : E → ℝ} {q : Chart V → ℝ≥0∞}

theorem kirillov_local_image [FiniteDimensional ℝ E] [DecidableEq ι]
    (b : Basis ι ℝ E) (hs : IsOpen S) (hi : Set.InjOn φ S)
    (ho : Set.MapsTo φ S (stratum z)) (hw : ContinuousOn w S)
    (hd : ∀ x ∈ S, ParamDensity C b φ x (w x))
    {B : Set E} (hb : MeasurableSet B) (hbs : B ⊆ S) :
    kirillovMeasure z (φ '' B) = ∫⁻ x in B, ENNReal.ofReal (w x) ∂b.addHaar := by
  let ψ := S.piecewise φ (fun _ ↦ 0)
  let v := S.piecewise w (fun _ ↦ 0)
  have hφ : ContinuousOn φ S :=
    fun x hx ↦ (hd x hx).1.continuousAt.continuousWithinAt
  have hψ : Measurable ψ := hφ.measurable_piecewise continuousOn_const hs.measurableSet
  have hv : Measurable v := hw.measurable_piecewise continuousOn_const hs.measurableSet
  have hp : Set.EqOn ψ φ S := fun _ h ↦ Set.piecewise_eq_of_mem _ _ _ h
  have he : ∀ x ∈ S, ParamDensity C b ψ x (v x) := by
    intro x hx
    have h : v x = w x := Set.piecewise_eq_of_mem _ _ _ hx
    rw [h]
    exact (hd x hx).local_eq (mem_of_superset (hs.mem_nhds hx) fun _ hy ↦ hp hy)
  rw [← Set.EqOn.image_eq (hp.mono hbs),kirillov_image b hs hψ (hp.injOn_iff.mpr hi)
    (fun x hx ↦ (hp hx).symm ▸ ho hx) hv he hb hbs]
  apply setLIntegral_congr_fun hb
  intro x hx
  simp only [v,Set.piecewise_eq_of_mem _ _ _ (hbs hx)]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
