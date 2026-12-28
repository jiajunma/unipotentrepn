import CombUnipotent.Theory.WavefrontBoundaryDescent

/-! # Kirillov mass of a Borel subset of a parametrized orbit -/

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

omit [MeasurableSpace E] [BorelSpace E] in
theorem ParamDensity.local_eq [DecidableEq ι] {b : Basis ι ℝ E} {x : E} {v : ℝ}
    {ψ : E → Chart V} (h : ParamDensity C b φ x v) (he : ψ =ᶠ[𝓝 x] φ) :
    ParamDensity C b ψ x v := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq,he.eq_of_nhds]
  exact h.2

theorem kirillov_image [FiniteDimensional ℝ E] [DecidableEq ι]
    (b : Basis ι ℝ E) (hs : IsOpen S) (hφ : Measurable φ) (hi : Set.InjOn φ S)
    (ho : Set.MapsTo φ S (stratum z)) (hw : Measurable w)
    (hd : ∀ x ∈ S, ParamDensity C b φ x (w x))
    {B : Set E} (hb : MeasurableSet B) (hbs : B ⊆ S) :
    kirillovMeasure z (φ '' B) = ∫⁻ x in B, ENNReal.ofReal (w x) ∂b.addHaar := by
  have hm := hb.image_of_measurable_injOn hφ (hi.mono hbs)
  have he : kirillovMeasure z (φ '' B) = (paramMeasure b φ w S) (φ '' B) := by
    rw [← (kksAtlas z).param b hs hφ hi ho hw hd,Measure.restrict_apply hm,
      Set.inter_eq_self_of_subset_left (Set.image_mono hbs)]
    rfl
  rw [he,← setLIntegral_one (φ '' B),param_restrict b hφ hw S hm measurable_const,
    Set.inter_comm S,hi.preimage_image_inter hbs]
  simp only [one_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
