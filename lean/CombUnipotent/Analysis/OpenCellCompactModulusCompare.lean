import CombUnipotent.Analysis.OpenCellCompactModulusAbstract

/-! # Comparison with the actual right-translation multiplier -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Modulus
variable {S H K : Type*} [Group S] [Group H] [MeasurableSpace S] [MeasurableSpace H]
  [MeasurableSpace K] [MeasurableInv S] [MeasurableMul₂ H]
  {η : S →* H} {d : H → ℝ≥0∞} {r : K → H} {f : H → ℝ≥0∞}
  {dk : Measure K} {ds : Measure S}
variable {Ω : Type*} [MeasurableSpace Ω] {q : H → Ω} {σ : Ω → H} {u : K → Ω}
  (C : Chart dk u q η d)
include C
variable (ds : Measure S) [SFinite ds] [ds.IsMulLeftInvariant]
  [SFinite dk] [MeasurableMul₂ S] [MeasurableInv H]
  (hη : Measurable η) (hd : Measurable d) (hu : Measurable u)
  (hσ : Measurable σ) (he : ∀ x ∈ Set.range q, q (σ x) = x)
include hη hd hu hσ he

theorem weighted_left (dh : Measure H) [SFinite dh] [dh.IsMulLeftInvariant] [dh.IsMulRightInvariant]
    (h : ∃ D, MeasurableSet D ∧ dh D ≠ 0 ∧ dh D ≠ ⊤)
    (a : H) (hf : Measurable f) :
    weighted dk ds η (σ ∘ u) d (fun y ↦ f (a*y)) = weighted dk ds η (σ ∘ u) d f := by
  have hr := hσ.comp hu
  have hx := sample_meas hη hr
  have hw := (hd.comp hx).inv
  have hm : Measurable (fun y ↦ f (a*y)) := hf.comp (measurable_const.mul measurable_id)
  rw [product dk ds hη hr hd hm,product dk ds hη hr hd hf]
  apply left (dk.prod ds) dh hx hw _ h a hf
  intro g F hF
  have hF' : Measurable (fun y ↦ F (y*g)) := hF.comp (measurable_id.mul measurable_const)
  exact ((product dk ds hη hr hd hF').symm.trans
    (right C hη hd ds hu hσ he g hF)).trans (product dk ds hη hr hd hF)

omit he [MeasurableInv H] [SFinite dk] [ds.IsMulLeftInvariant] in
theorem compare_character {c : ℝ≥0∞} {a : S}
    (hc : ∀ F : S → ℝ≥0∞, Measurable F →
      (∫⁻ s, F (s*a) ∂ds) = c * ∫⁻ s, F s ∂ds)
    (hf : Measurable f) :
    weighted dk ds η (σ ∘ u) d (fun y ↦ f (η a⁻¹*y)) =
      d (η a⁻¹) * c * weighted dk ds η (σ ∘ u) d f := by
  have hl := lift_meas hd hf
  have hm : Measurable fun k ↦ ∫⁻ s, lift d f (η s⁻¹ * (σ ∘ u) k) ∂ds :=
    (hl.comp (sample_meas hη (hσ.comp hu))).lintegral_prod_right'
  rw [weighted,weighted,← lintegral_const_mul _ (f := fun k ↦
    ∫⁻ s, lift d f (η s⁻¹ * (σ ∘ u) k) ∂ds) hm]
  apply lintegral_congr
  intro k
  let l := fun s : S ↦ lift d f (η s⁻¹ * (σ ∘ u) k)
  have h : Measurable l := hl.comp ((hη.comp measurable_inv).mul measurable_const)
  change _ = _ * ∫⁻ s, l s ∂ds
  rw [mul_assoc,← hc l h,← lintegral_const_mul _ (f := fun s ↦ l (s*a))
    (h.comp (measurable_id.mul measurable_const))]
  apply lintegral_congr
  intro s
  simp only [l,lift,mul_inv_rev,map_mul,mul_assoc]
  rw [C.covariant a⁻¹,ENNReal.mul_inv (.inl (C.positive _)) (.inl (C.finite _)),← mul_assoc (d _),
      ← mul_assoc (d _),ENNReal.mul_inv_cancel (C.positive _) (C.finite _),one_mul]

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
