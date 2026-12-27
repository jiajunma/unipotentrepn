import CombUnipotent.Analysis.OpenCellCompactModulusTheorem

/-! # The modulus of an open-orbit stabilizer by restriction -/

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
open Induction
variable {H S : Type*} [Group H] [Group S] [MeasurableSpace H]
  {η : S →* H} {b : H →* J}
  [BorelSpace K] [MeasurableSpace Ω] [BorelSpace Ω]
  (R : OrbitModel P p i δ dk)
  (hs : ∀ h, b h ∈ P ↔ ∃ s, h = η s)
  (hu : ∀ᵐ k ∂dk, p (i k) ∈ Set.range (p ∘ b))
include R hs

include hu in
theorem OrbitModel.modulus_chart :
    Modulus.Chart dk (p ∘ i) (p ∘ b) η (fun h ↦ (δ (b h) : ℝ≥0∞)) := by
  refine ⟨hu,?_,fun h ↦ ENNReal.coe_ne_zero.mpr (R.positive _).ne',
    fun _ ↦ ENNReal.coe_ne_top,?_,?_⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,R.quotient,← map_inv,← map_mul,hs]
    exact exists_congr fun _ ↦ mul_inv_eq_iff_eq_mul
  · intro s x
    rw [map_mul,R.covariant _ ((hs _).mpr ⟨s,rfl⟩),ENNReal.coe_mul]
  intro r _ hr g F hF
  obtain ⟨A,hA⟩ := R.jacobian (b g)
  have hm : Measurable (fun k ↦ F (p (i k))) :=
    hF.comp (R.projection.comp R.compact).measurable
  have e := lintegral_map (μ := dk.withDensity (fun k ↦ ENNReal.ofReal (A.jac k))) hm A.meas
  rw [A.push,lintegral_withDensity_eq_lintegral_mul _ A.measJac.ennreal_ofReal
    (g := fun k ↦ F (p (i (A.move k)))) (hm.comp A.meas)] at e
  refine Eq.trans ?_ e.symm
  apply lintegral_congr_ae
  filter_upwards [hr] with k hk
  change p (b (r k)) = p (i k) at hk
  simp only [Pi.mul_apply,Function.comp_apply,map_mul,(hA k).1,(hA k).2,
    R.right hk,R.factor hk,ENNReal.coe_mul,← ENNReal.coe_nnreal_eq]
  rw [mul_assoc _ (δ (b (r k)) : ℝ≥0∞),ENNReal.mul_inv_cancel
    (ENNReal.coe_ne_zero.mpr (R.positive _).ne') ENNReal.coe_ne_top,mul_one]

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [WeaklyLocallyCompactSpace H]
  [BorelSpace H] [SecondCountableTopology H]
  [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  [T2Space Ω] [IsFiniteMeasure dk] [NeZero dk]
  (hb : Continuous b) (hη : Continuous η) (hf : IsCompact (η.ker : Set S))

include hb hη hf hu in
theorem OrbitModel.modulus (ds : Measure S) [ds.IsHaarMeasure]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
    (s : S) (F : S → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t, F (t*s) ∂ds) = (δ (b (η s)) : ℝ≥0∞) * ∫⁻ t, F t ∂ds := by
  have hc : IsClosed (η.range : Set H) := by
    rw [show (η.range : Set H) = {h | p (b h) = p 1} by
      ext x
      change (∃ s, η s = x) ↔ p (b x) = p 1
      rw [R.quotient,inv_one,mul_one,hs]
      exact exists_congr fun _ ↦ eq_comm]
    exact isClosed_eq (R.projection.comp hb) continuous_const
  have hd : Measurable (fun x ↦ (δ (b x) : ℝ≥0∞)) := by
    simp only [ENNReal.coe_nnreal_eq]
    exact (R.multiplier.comp hb).measurable.coe_nnreal_real.ennreal_ofReal
  exact (R.modulus_chart hs hu).modulus (R.projection.comp R.compact).measurable
    (R.projection.comp hb) (Gram.proper_range η hη hc hf) hd ds dh s F hF

end Compact
end BMSZ.Analysis.OpenCell
