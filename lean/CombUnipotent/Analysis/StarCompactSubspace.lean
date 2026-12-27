import CombUnipotent.Analysis.StarCompactClosed
import CombUnipotent.Analysis.QuotientDualDescent

/-! # Admissibility and Schwartz generation imply the required closed images -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {H U W Z : Type*} [Group H] [MeasurableSpace H]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {π : H → U →L[ℂ] U} {ρ : H → Z →L[ℂ] Z} {C : Pairing W Z}
  {K : Type*} [Group K] {i : K →* H} {dg : Measure H} {test : Set (H → ℂ)}

variable [IsTopologicalAddGroup W] {τ : H →* (W →L[ℂ] W)}

def restricted (τ : H →* (W →L[ℂ] W)) (S : Submodule ℂ W)
    (h : ∀ g w, w ∈ S → τ g w ∈ S) : H →* (S →L[ℂ] S) where
  toFun g := (τ g).restrict (fun w ↦ h g w)
  map_one' := by
    ext x
    change τ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g l := by
    ext x
    change τ (g*l) x.val = τ g (τ l x.val)
    rw [map_mul]
    rfl

theorem GeneratesClosed.of_subrepresentations
    (hg : ∀ (S : Submodule ℂ W), IsClosed (S : Set W) →
      ∀ h : ∀ g w, w ∈ S → τ g w ∈ S,
      Generated dg test (restricted τ S h) (FiniteOrbit i (restricted τ S h))) :
    GeneratesClosed dg test i τ := by
  intro S hs h w hw
  obtain ⟨n,k,v,hk,hv,he⟩ := hg S hs h ⟨w,hw⟩
  refine ⟨n,k,fun r ↦ (v r).val,hk,fun r ↦ ⟨(v r).prop,?_⟩,fun L ↦ he (L.comp S.subtypeL)⟩
  exact FiniteOrbit.map (ρ := τ) S.subtypeL (fun _ _ ↦ rfl) (hv r)

variable [TopologicalSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
  [SigmaFinite dg] {r : H → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [CompactSpace K] [OpensMeasurableSpace K]
  [MeasurableInv K] [ContinuousInv K] [SecondCountableTopology K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  [ContinuousConstSMul ℂ W]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [FirstCountableTopology X] [CompleteSpace X]
  {a : H → X →L[ℂ] X}

theorem closed_images_of_moderate (hi : Continuous i)
    (c : CompactSource dk i τ ρ C) (hs : ∀ x, Continuous fun g ↦ a g x)
    (hm : Moderate r a)
    (hg : ∀ (S : Submodule ℂ W), IsClosed (S : Set W) →
      ∀ h : ∀ g w, w ∈ S → τ g w ∈ S, SchwartzGenerated dg r i (restricted τ S h)) :
    ClosedImages a τ := by
  refine closed_images c (accepts_compact fun x ↦ ?_) (accepts_rapid hs hm)
    (GeneratesClosed.of_subrepresentations fun S hS h ↦ (hg S hS h).generate)
  simpa only [Function.comp_def,map_inv] using ((hs x).comp hi).comp continuous_inv
end BMSZ.Analysis.StarExact
