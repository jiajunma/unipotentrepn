import CombUnipotent.Theory.WavefrontPatchDensity

/-! # Moving the target cutoff through the parametrization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C zs}
  (W : PatchWindow hp N u v A c)

theorem lintegral_concentrated_support {E : Type} [MeasurableSpace E] {μ : Measure E}
    {A : Set E} (ha : MeasurableSet A) {q : E → ℝ≥0∞} (h : ∀ᵐ x ∂μ, q x ≠ 0 → x ∈ A) :
    (∫⁻ x, q x ∂μ) = ∫⁻ x in A, q x ∂μ := by
  rw [← lintegral_indicator ha]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  by_cases he : x ∈ A
  · exact (Set.indicator_of_mem he q).symm
  rw [Set.indicator_of_notMem he]
  exact not_imp_comm.mp hx he

theorem PatchWindow.target_cut {D : Orbital C zs}
    {q : Chart V → ℝ≥0∞} (hq : Function.support q ⊆ W.target) :
    (∫⁻ x, q x ∂D.μ v) = ∫⁻ x in W.target ∩ stratum v, q x ∂D.μ v := by
  obtain ⟨B,F,hB,hF,e⟩ := stratum_locally_closed v
  have hm : MeasurableSet (stratum v) := by
    rw [e]
    exact hB.measurableSet.inter hF.measurableSet
  refine lintegral_concentrated_support (W.open_target.measurableSet.inter hm) ?_
  exact (D.concentrated v).mono fun _ h he ↦ ⟨hq he,h⟩

theorem PatchWindow.parameter_cut (a : ℝ≥0)
    {q : Chart V → ℝ≥0∞} (hq : Function.support q ⊆ W.target) :
    (∫⁻ p in W.area, q (W.point p) * ENNReal.ofReal (W.weight a p) ∂W.basis.addHaar) =
      ∫⁻ p in W.rectangle, q (W.point p) * ENNReal.ofReal (W.weight a p) ∂W.basis.addHaar := by
  rw [← lintegral_indicator W.open_area.measurableSet,
    ← lintegral_indicator W.open_rectangle.measurableSet]
  apply lintegral_congr
  intro p
  by_cases hp' : p ∈ W.rectangle
  · rw [Set.indicator_of_mem hp']
    by_cases he : W.point p ∈ W.target
    · exact Set.indicator_of_mem (show p ∈ W.area from ⟨hp',he⟩) _
    rw [Set.indicator_of_notMem (show p ∉ W.area from fun h ↦ he h.2)]
    rw [show q (W.point p) = 0 by by_contra h;exact he (hq h),zero_mul]
  rw [Set.indicator_of_notMem (show p ∉ W.area from fun h ↦ hp' h.1),
    Set.indicator_of_notMem hp']

end BMSZ.Theory.WavefrontRow.Incidence.Germs
