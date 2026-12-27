import CombUnipotent.Analysis.CartanPatchNull

/-!
# Transport of radial integrals by compact averaging

For singular orbits we can allow a null enlargement of the patch.
The argument uses Tonelli for nonnegative functions and works even
when the integral is infinite.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open MeasureTheory Set
open scoped ENNReal

variable {G Z : Type*} [MeasurableSpace G] [MeasurableSpace Z]
    (dg : Measure G) (dk : Measure Z) [SFinite dg] [SFinite dk]
    (act : Z → G → G) (hm : Measurable (Function.uncurry act))
    (hp : ∀ k, MeasurePreserving (act k) dg dg)
    {φ : G → ℝ≥0∞} (hφ : Measurable φ) (hi : ∀ k g, φ (act k g) = φ g)

include hm hp hφ hi in
theorem average (U : Set G) (hu : MeasurableSet U) :
    (∫⁻ g in U, φ g ∂dg) * dk univ =
      ∫⁻ g, φ g * dk ((fun z ↦ act z g) ⁻¹' U) ∂dg := by
  let f := fun z g ↦ U.indicator φ (act z g)
  have hf : Measurable (Function.uncurry f) := (hφ.indicator hu).comp hm
  have hz (z : Z) : (∫⁻ g, f z g ∂dg) = ∫⁻ g in U, φ g ∂dg :=
    ((hp z).lintegral_comp (hφ.indicator hu)).trans (lintegral_indicator hu φ)
  have hg (g : G) : (∫⁻ z, f z g ∂dk) = φ g * dk ((fun z ↦ act z g) ⁻¹' U) := by
    have h : Measurable (fun z ↦ act z g) := hm.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_const (hu.preimage h)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hh : act z g ∈ U
    · exact (indicator_of_mem hh φ).trans ((hi z g).trans
        (indicator_of_mem (show z ∈ (fun z ↦ act z g) ⁻¹' U from hh) (fun _ ↦ φ g)).symm)
    · exact (indicator_of_notMem hh φ).trans
        (indicator_of_notMem (show z ∉ (fun z ↦ act z g) ⁻¹' U from hh) (fun _ ↦ φ g)).symm
  rw [← lintegral_const]
  simp_rw [← hg]
  rw [← lintegral_lintegral_swap hf.aemeasurable]
  exact lintegral_congr fun z ↦ (hz z).symm

include hm hp hφ hi in
theorem average_squeeze {U N : Set G} (hu : MeasurableSet U) (hn : dg N = 0)
    {b : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ∞)
    (h : ∀ g, dk ((fun z ↦ act z g) ⁻¹' U) ≤ b ∧
      b ≤ dk ((fun z ↦ act z g) ⁻¹' (U ∪ N))) :
    (∫⁻ g, φ g ∂dg) = (b⁻¹ * dk univ) * ∫⁻ g in U, φ g ∂dg := by
  let T := U ∪ toMeasurable dg N
  have ht : MeasurableSet T := hu.union (measurableSet_toMeasurable dg N)
  have he : dg.restrict T = dg.restrict U := by
    apply Measure.restrict_congr_set
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ ((measure_toMeasurable N).trans hn),?_⟩
    · exact fun _ hx ↦ hx.1.resolve_left hx.2
    · rw [sdiff_eq_empty.mpr subset_union_left,measure_empty]
  have ht' : U ∪ N ⊆ T := union_subset_union_right _ (subset_toMeasurable dg N)
  have eq : b * (∫⁻ g, φ g ∂dg) = (∫⁻ g in U, φ g ∂dg) * dk univ := by
    rw [mul_comm b,← lintegral_mul_const b hφ]
    apply le_antisymm
    · rw [← he,average dg dk act hm hp hφ hi T ht]
      exact lintegral_mono fun g ↦ mul_le_mul' le_rfl
        ((h g).2.trans (measure_mono (preimage_mono ht')))
    · rw [average dg dk act hm hp hφ hi U hu]
      exact lintegral_mono fun g ↦ mul_le_mul' le_rfl (h g).1
  rw [mul_assoc,mul_comm (dk univ),← eq,ENNReal.inv_mul_cancel_left hb hb']

end BMSZ.Analysis.Polar
