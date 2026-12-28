import CombUnipotent.Theory.WavefrontKKSSum

/-! # The single-group Liouville integration rule -/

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

theorem KKSAtlas.param [FiniteDimensional ℝ E] [DecidableEq ι] (a : KKSAtlas z)
    (b : Basis ι ℝ E) (hs : IsOpen S) (hφ : Measurable φ) (hi : Set.InjOn φ S)
    (ho : Set.MapsTo φ S (stratum z)) (hw : Measurable w)
    (hd : ∀ x ∈ S, ParamDensity C b φ x (w x)) :
    a.measure.restrict (φ '' S) = paramMeasure b φ w S :=
  a.glue (hs.measurableSet.image_of_measurable_injOn hφ hi)
    (param_ae b hφ w hs.measurableSet (stratum_borel z) ho)
    (fun n ↦ (a.patch n).overlap b hs hφ hi ho hw hd)

theorem KKSAtlas.law (a : KKSAtlas z) : LiouvilleRule z a.measure := by
  intro E ι _ _ _ _ _ _ _ b S hs φ hφ hi ho w hw hd f hf
  rw [a.param b hs hφ hi ho hw hd,param_integral b hφ hw S hf]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
