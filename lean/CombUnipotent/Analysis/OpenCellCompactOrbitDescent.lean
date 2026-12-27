import CombUnipotent.Analysis.OpenCellCompactOrbitDouble

/-! # Descent of the parabolic weight and properness along the orbit -/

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
variable {G H X : Type*} [Group G] [Group H] [Group X]
  {a : G →* J} {b : H →* J} {m : G →* H} {j : X →* H}
variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup X] [IsTopologicalGroup J]
  (R : OrbitModel P p i δ dk) (D : Double P δ a b m)
  (ha : Continuous a) (hb : Continuous b) (hj : Continuous j)
  (h : SmallStabilizer P a b j)
include R D h

omit [IsTopologicalGroup J] [TopologicalSpace H] in
theorem cell_preimage (C : Set (X × G)) (hc : IsCompact C) :
    ∃ E, IsCompact E ∧
      (p ∘ lift a b j) ⁻¹' ((p ∘ lift a b j) '' C) ⊆ E := by
  obtain ⟨W,hW,he⟩ := h
  refine ⟨_,(hW.prod hc).image (show Continuous (fun z : (X × G) × (X × G) ↦
    shift z.1 z.2) from (continuous_fst.fst.mul continuous_snd.fst).prodMk
    (continuous_snd.snd.mul continuous_fst.snd)),?_⟩
  rintro z ⟨t,ht,e⟩
  have hs : lift a b j (shift z t⁻¹) ∈ P := by
    rw [D.mul,D.inv]
    exact (R.quotient _ _).mp e.symm
  exact ⟨⟨_,t⟩,⟨he _ hs,ht⟩,by simp [shift,mul_assoc]⟩

include ha hb hj
omit [IsTopologicalGroup X] in
theorem cell_constant : Function.FactorsThrough (δ ∘ lift a b j) (p ∘ lift a b j) := by
  intro z t e
  have hs : lift a b j (shift z t⁻¹) ∈ P := by
    rw [D.mul,D.inv]
    exact (R.quotient _ _).mp e
  have h₁ := weight_stabilizer R D ha hb hj h _ hs
  rw [D.mul,D.inv] at h₁
  change δ (lift a b j z) = δ (lift a b j t)
  rw [R.ratio e,h₁,one_mul]

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [MeasurableSpace G] [MeasurableSpace X] [BorelSpace G] [BorelSpace X]
  [SecondCountableTopology G]
  [SigmaCompactSpace G] [CompactSpace X]
  [BorelSpace K] [SecondCountableTopology K]
  (ν : Measure X) (μ : Measure G)
  [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [SFinite ν] [SFinite μ]

theorem transported
    (hf : ∀ᵐ k ∂dk, ∃ z, p (i k) = p (lift a b j z)) :
    ∃ (w : Ω → ℝ≥0) (A : X × G → Change dk),
      OrbitTransport dk (ν.prod μ) (p ∘ i) (p ∘ lift a b j) w A ∧
      ∀ z, w (p (lift a b j z)) = δ (lift a b j z) := by
  have hl := lift_cont ha hb hj
  obtain ⟨w,hw,e⟩ := cell_weight (R.projection.comp hl) (R.multiplier.comp hl)
    (cell_constant R D ha hb hj h)
  change ∀ z, w (p (lift a b j z)) = δ (lift a b j z) at e
  choose A hA using fun t ↦ R.jacobian (lift a b j t)
  refine ⟨w,A,⟨(R.projection.comp R.compact).measurable,
    (R.projection.comp hl).measurable,hw,hf,?_,?_,?_,?_⟩,e⟩
  · have hh : Continuous fun y : (X × G) × K ↦ p (i y.2 * lift a b j y.1) :=
      R.projection.comp ((R.compact.comp continuous_snd).mul (hl.comp continuous_fst))
    exact (hh.congr (fun y ↦ (hA y.1 y.2).1.symm)).measurable
  · intro z
    refine ⟨shift z,(measurePreserving_mul_left ν z.1).prod
      (measurePreserving_mul_right μ z.2),fun k hk t ↦ ?_⟩
    simp only [Function.comp_apply,D.mul,(hA t k).1]
    exact R.right hk _
  · refine ⟨Inv.inv,(Measure.measurePreserving_inv ν).prod
      (Measure.measurePreserving_inv μ),fun t k ↦ ?_⟩
    simp only [Function.comp_apply,(hA t⁻¹ _).1,R.right (hA t k).1,D.inv,mul_inv_cancel_right]
  · rintro k ⟨z,hz⟩ t
    change p (i k) = p (lift a b j z) at hz
    simp only [Function.comp_apply,(hA t k).1,(hA t k).2,R.right hz,hz,← D.mul,e]
    rw [D.mul,R.factor hz.symm,NNReal.coe_mul]

end Compact
end BMSZ.Analysis.OpenCell
