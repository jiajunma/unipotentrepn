import CombUnipotent.Analysis.OpenCellCompactModulusFunctional

/-! # Right invariance from the Jacobian on the conull orbit -/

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

omit [MeasurableInv S] [MeasurableSpace S] [MeasurableMul₂ H] in
theorem ratio (s : S) (x g : H) :
    d (x*g) * (d x)⁻¹ * (d (η s * (x*g)))⁻¹ = (d (η s * x))⁻¹ := by
  have he (h) : (d (η s * h))⁻¹ = (d (η s))⁻¹ * (d h)⁻¹ := by
    rw [C.covariant,ENNReal.mul_inv (.inl (C.positive _)) (.inl (C.finite _))]
  rw [he,he]
  calc
    _ = d (x*g) * (d (x*g))⁻¹ * ((d (η s))⁻¹ * (d x)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (C.positive _) (C.finite _),one_mul]

variable [MeasurableMul₂ S]
omit [MeasurableInv S] [MeasurableMul₂ H] in
theorem equal_integral (ds : Measure S) [ds.IsMulLeftInvariant]
    {x y : H} (e : q x = q y) {F : H → ℝ≥0∞} (hf : Measurable fun s : S ↦ F (η s⁻¹ * y)) :
    (∫⁻ s, F (η s⁻¹ * x) ∂ds) = ∫⁻ s, F (η s⁻¹ * y) ∂ds := by
  obtain ⟨t,rfl⟩ := (C.equal x y).mp e
  simpa only [mul_inv_rev,inv_inv,map_mul,mul_assoc] using
    (measurePreserving_mul_left ds t⁻¹).lintegral_comp hf

theorem right (hη : Measurable η) (hd : Measurable d)
    (ds : Measure S) [SFinite ds] [ds.IsMulLeftInvariant]
    (hu : Measurable u) (hσ : Measurable σ) (he : ∀ x ∈ Set.range q, q (σ x) = x)
    (g : H) (hf : Measurable f) :
    weighted dk ds η (σ ∘ u) d (fun x ↦ f (x*g)) = weighted dk ds η (σ ∘ u) d f := by
  let l := fun y ↦ ∫⁻ s, lift d f (η s⁻¹ * σ y) ∂ds
  have hl : Measurable l := ((lift_meas hd hf).comp
    (sample_meas hη hσ)).lintegral_prod_right'
  have hh : ∀ᵐ k ∂dk, q ((σ ∘ u) k) = u k := C.full.mono fun k ↦ he _
  refine Eq.trans ?_ (C.jacobian _ (hσ.comp hu) hh g l hl)
  apply lintegral_congr
  intro k
  let x := (σ ∘ u) k
  have hm (y : H) : Measurable fun s : S ↦ lift d f (η s⁻¹ * y) :=
    (lift_meas hd hf).comp ((hη.comp measurable_inv).mul measurable_const)
  have e : l (q (x*g)) = ∫⁻ s, lift d f (η s⁻¹ * (x*g)) ∂ds :=
    equal_integral C ds (he _ (Set.mem_range_self (x*g))) (hm _)
  rw [e,← lintegral_const_mul _ (hm _)]
  apply lintegral_congr
  intro s
  change (d (η s⁻¹ * x))⁻¹ * f (η s⁻¹ * x * g) =
    d (x*g) * (d x)⁻¹ * ((d (η s⁻¹ * (x*g)))⁻¹ * f (η s⁻¹ * (x*g)))
  rw [← mul_assoc _ _ (f _),ratio C,mul_assoc]

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
