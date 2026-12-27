import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

/-! # Parabolic and compact two-sided translates on a transitive space -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
namespace Iwasawa
variable [IsTopologicalGroup J] [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
  [IsTopologicalGroup K] [BorelSpace K] [SecondCountableTopology K]
  (R : Flag P p i δ) {dp : Measure P} {dj : Measure J}
  [dp.IsMulLeftInvariant] [dk.IsMulLeftInvariant] [SFinite dp] [SFinite dk]

def act (i : K →* J) (z : P × K) (x : J) : J := z.1 * x * i z.2
def rev (i : K →* J) (z : P × K) (x : J) : J := (z.1 : J)⁻¹ * x * i z.2⁻¹

include R

omit [dp.IsMulLeftInvariant] [dk.IsMulLeftInvariant] [IsTopologicalGroup K] in
theorem act_meas : Measurable (Function.uncurry (act (P := P) i)) :=
  ((continuous_subtypeVal.comp continuous_fst.fst).mul continuous_snd |>.mul
    (R.compact.comp continuous_fst.snd)).measurable

omit [dp.IsMulLeftInvariant] [dk.IsMulLeftInvariant] in
theorem rev_meas : Measurable (Function.uncurry (rev (P := P) i)) :=
  ((continuous_subtypeVal.comp continuous_fst.fst).inv.mul continuous_snd |>.mul
    (R.compact.comp continuous_fst.snd.inv)).measurable

omit [dp.IsMulLeftInvariant] [SFinite dp] in
theorem act_lintegral (hm : Modulus δ dp) (dk : Measure K) [dk.IsMulLeftInvariant] [SFinite dk]
    (x : J) {F : J → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (act i z x) ∂dp.prod dk) =
      (δ x : ℝ≥0∞) * ∫⁻ z, F (act i z 1) ∂dp.prod dk := by
  obtain ⟨t,k,rfl,_⟩ := R.decompose x
  have hu (x : J) : Measurable (fun z : P × K ↦ F (act i z x)) :=
    hf.comp ((act_meas R).comp (measurable_id.prodMk measurable_const))
  have hw : Measurable (fun t : P ↦ ∫⁻ k, F (t*i k) ∂dk) := by
    simpa [act] using! (hu 1).lintegral_prod_right'
  rw [lintegral_prod _ (hu _).aemeasurable,lintegral_prod _ (hu _).aemeasurable,
    R.covariant _ t.prop,R.one,mul_one]
  simp only [act,mul_one]
  rw [← hm t _ hw]
  apply lintegral_congr
  intro r
  have hc : Measurable (fun y ↦ F (↑(r*t) * i y)) :=
    hf.comp (continuous_const.mul R.compact).measurable
  simpa only [map_mul,Subgroup.coe_mul,mul_assoc] using
    (measurePreserving_mul_left dk k).lintegral_comp hc

theorem rev_lintegral (dp : Measure P) [dp.IsMulLeftInvariant] [SFinite dp]
    (dk : Measure K) [dk.IsMulRightInvariant] [SFinite dk]
    (x : J) {F : J → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (rev i z x) ∂dp.prod dk) =
      ∫⁻ z, F (rev i z 1) ∂dp.prod dk := by
  obtain ⟨t,k,rfl,_⟩ := R.decompose x
  have hu : Measurable (fun z : P × K ↦ F (rev i z 1)) :=
    hf.comp ((rev_meas R).comp (measurable_id.prodMk measurable_const))
  simpa only [rev,Prod.map,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,
    inv_inv,map_mul,mul_one,mul_assoc] using
    ((measurePreserving_mul_left dp t⁻¹).prod (measurePreserving_mul_right dk k⁻¹)).lintegral_comp hu

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
