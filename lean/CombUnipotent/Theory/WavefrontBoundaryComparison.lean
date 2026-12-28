import CombUnipotent.Theory.WavefrontBoundaryWindow

/-! # An upper bound for the mass of the image on one chart -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z) {U B : Set (Chart V)}
    {f : Chart V → Chart V} {c : ℝ≥0∞}

def KKSChart.JacobianBound (p : KKSChart z) (f : Chart V → Chart V)
    (U : Set (Chart V)) (c : ℝ≥0∞) : Prop :=
  ∃ v : ModelSpace p.dim → ℝ, ContinuousOn v (p.window U) ∧
    ∀ y ∈ p.window U, ParamDensity C (modelBasis p.dim) (f ∘ p.coord) y (v y) ∧
      ENNReal.ofReal (v y) ≤ c * ENNReal.ofReal (p.weight y)

theorem KKSChart.transfer (hu : IsOpen U) (hi : Set.InjOn f U)
    (ho : ∀ x ∈ U, x ∈ stratum z → f x ∈ stratum z)
    (hj : p.JacobianBound f U c) (hb : MeasurableSet B) (hbu : B ⊆ U) (ht : B ⊆ p.target) :
    kirillovMeasure z (f '' (B ∩ stratum z)) ≤ c * kirillovMeasure z B := by
  obtain ⟨v,hv,hw⟩ := hj
  have he : Set.InjOn (f ∘ p.coord) (p.window U) :=
    hi.comp (p.injective.mono Set.inter_subset_left) (fun _ hx ↦ hx.2)
  have hm : Set.MapsTo (f ∘ p.coord) (p.window U) (stratum z) :=
    fun _ hx ↦ ho _ hx.2 (p.image hx.1)
  rw [← p.window_image ht,← Set.image_comp,kirillov_local_image _ (p.open_window hu)
    he hm hv (fun y hy ↦ (hw y hy).1) (p.window_measurable hb) (p.window_mono hbu)]
  have h := kirillov_image _ p.open_domain p.measurable p.injective p.image p.measurable_weight
    p.density (p.window_measurable hb) Set.inter_subset_left
  rw [p.window_image ht] at h
  refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.inter_subset_left :
    B ∩ stratum z ⊆ B)) c)
  rw [h,← lintegral_const_mul _ p.measurable_weight.ennreal_ofReal]
  exact setLIntegral_mono' (p.window_measurable hb) fun y hy ↦
    (hw y (p.window_mono hbu hy)).2

end BMSZ.Theory.WavefrontRow.Incidence.Germs
