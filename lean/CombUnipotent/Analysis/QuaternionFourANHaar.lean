import CombUnipotent.Analysis.SphericalVectorIwasawa

/-! # Computing the modular character in triangular coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

/-- Exponential coordinates in the split torus and two successive additive
layers of the nilradical. Right translations act by successive translations. -/
structure RootChart (B A P Z : Type*) [TopologicalSpace B] [Group B]
    [TopologicalSpace A] [AddCommGroup A] [TopologicalSpace P] [AddCommGroup P]
    [TopologicalSpace Z] [AddCommGroup Z] where
  split : (A × P × Z) ≃ₜ B
  right : ∀ b : B, ∃ t : A, ∀ a : A, ∃ p : P, ∀ q : P, ∃ w : Z, ∀ z : Z,
    split (a,q,z) * b = split (a+t,q+p,z+w)

namespace RootChart
theorem iterate {A P Z : Type*} [MeasureSpace A] [MeasureSpace P] [MeasureSpace Z]
    [SigmaFinite (volume : Measure P)] [SigmaFinite (volume : Measure Z)]
    (f : A × P × Z → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ a, ∫⁻ p, ∫⁻ z, f (a,p,z) := by
  refine (lintegral_prod (μ := volume) (ν := volume) f hf.aemeasurable).trans ?_
  refine lintegral_congr fun a ↦ ?_
  exact lintegral_prod (μ := volume) (ν := volume) _
    (hf.comp (measurable_const.prodMk measurable_id')).aemeasurable

variable {B A P Z : Type*} [TopologicalSpace B] [Group B] [IsTopologicalGroup B]
    [MeasureSpace A] [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
    [MeasureSpace P] [TopologicalSpace P] [AddCommGroup P] [IsTopologicalAddGroup P]
    [MeasureSpace Z] [TopologicalSpace Z] [AddCommGroup Z] [IsTopologicalAddGroup Z]
    [BorelSpace A] [BorelSpace P] [BorelSpace Z]
    [SecondCountableTopology A] [SecondCountableTopology P] [SecondCountableTopology Z]
    [IsAddHaarMeasure (volume : Measure A)] [IsAddHaarMeasure (volume : Measure P)]
    [IsAddHaarMeasure (volume : Measure Z)]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure P)]
    [SigmaFinite (volume : Measure Z)]
    [MeasurableSpace B] [BorelSpace B]
    (C : RootChart B A P Z)

omit [SecondCountableTopology A] [SigmaFinite (volume : Measure A)] in
theorem translate (f : B → ℝ≥0∞) (hf : Measurable f) (b : B) :
    (∫⁻ x, f (C.split x * b)) = ∫⁻ x, f (C.split x) := by
  have hm : Measurable (fun x ↦ f (C.split x)) := hf.comp C.split.continuous.measurable
  have hn : Measurable (fun x ↦ f (C.split x * b)) := hf.comp (C.split.continuous.mul continuous_const).measurable
  obtain ⟨t,ht⟩ := C.right b
  rw [iterate _ hn, iterate _ hm]
  rw [← lintegral_add_right_eq_self (fun a ↦ ∫⁻ p, ∫⁻ z, f (C.split (a,p,z))) t]
  refine lintegral_congr fun a ↦ ?_
  obtain ⟨p,hp⟩ := ht a
  rw [← lintegral_add_right_eq_self (fun q ↦ ∫⁻ z, f (C.split (a+t,q,z))) p]
  refine lintegral_congr fun q ↦ ?_
  obtain ⟨w,hw⟩ := hp q
  simp only [hw]
  exact lintegral_add_right_eq_self (fun z ↦ f (C.split (a+t,q+p,z))) w

def invSplit := C.split.trans (Homeomorph.inv B)

def db : Measure B := volume.map C.invSplit

instance : C.db.IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map volume C.invSplit
  open_pos U hU h := by
    rw [db,Measure.map_apply C.invSplit.continuous.measurable hU.measurableSet]
    exact (hU.preimage C.invSplit.continuous).measure_ne_zero _
      (h.preimage C.invSplit.surjective)
  map_mul_left_eq_self b := by
    ext S hs
    let f : B → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hs
    have ht := C.translate (f ∘ Inv.inv) (hf.comp measurable_inv) b⁻¹
    simp only [Function.comp_apply,mul_inv_rev,inv_inv] at ht
    have eh (ν : Measure B) : ν S = ∫⁻ x, f x ∂ν := by
      rw [show f = _ from rfl,lintegral_indicator hs,setLIntegral_const,one_mul]
    rw [eh,eh C.db,lintegral_map hf (measurable_const_mul b),db,
      lintegral_map (f := fun x ↦ f (b*x)) (hf.comp (measurable_const_mul b)) C.invSplit.continuous.measurable,
      lintegral_map hf C.invSplit.continuous.measurable]
    exact ht

variable [LocallyCompactSpace B] [SecondCountableTopology B] [T2Space B]

omit [SecondCountableTopology A] [SigmaFinite (volume : Measure A)] in
theorem modular (b : B) (f : A × P × Z → A × P × Z) (hf : Measurable f) (u : ℝ≥0∞)
    (hc : ∀ x, b⁻¹ * C.split x * b = C.split (f x))
    (hm : Measure.map f volume = u • volume) :
    (modularCharacter b : ℝ≥0∞) = u := by
  have he : (fun y ↦ b⁻¹ * y * b) ∘ C.invSplit = C.invSplit ∘ f := by
    ext1 x
    change b⁻¹ * (C.split x)⁻¹ * b = (C.split (f x))⁻¹
    rw [← hc,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have h : (modularCharacter b : ℝ≥0∞) • C.db = u • C.db := by
    change modularCharacterFun b • C.db = _
    rw [← map_right_mul_eq_modularCharacterFun_smul]
    have hleft := map_mul_left_eq_self (μ := C.db) b⁻¹
    conv_lhs => arg 2; rw [← hleft]
    rw [Measure.map_map (measurable_mul_const b) (measurable_const_mul b⁻¹),db,
      Measure.map_map ((measurable_mul_const b).comp (measurable_const_mul b⁻¹))
        C.invSplit.continuous.measurable]
    change Measure.map ((fun y ↦ b⁻¹ * y * b) ∘ C.invSplit) volume = _
    rw [he,← Measure.map_map C.invSplit.continuous.measurable hf,hm,Measure.map_smul]
    exact C.invSplit.continuous.aemeasurable
  obtain ⟨S,hS,hb⟩ := exists_compact_mem_nhds b
  have h₀ := congrArg (fun μ : Measure B ↦ μ S) h
  exact (ENNReal.mul_left_inj (measure_pos_of_mem_nhds C.db hb).ne'
    hS.measure_lt_top.ne).mp h₀

end RootChart
end BMSZ.Analysis.Positive
