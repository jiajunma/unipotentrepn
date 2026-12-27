import CombUnipotent.Analysis.StarGenerationIterate

/-! # Generation of an irreducible globalisation from a scalar coefficient estimate -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay.Weight
open MeasureTheory Filter Topology QuotientDual OpenCell.Frechet

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [SecondCountableTopology G] {dg : Measure G} [SigmaFinite dg] {w : G → ℝ} (W : Weight dg w)
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [FirstCountableTopology X] [CompleteSpace X] [PolynormableSpace ℂ X]
  {t : G → X →L[ℂ] X} {v : X}

/-- Scalar coefficient comparison at one orbit suffices. The kernel
constructed below is a single continuous function with every weighted
absolute moment finite. -/
theorem reproduce (ht : ∀ x, Continuous fun g ↦ t g x) (hm : Moderate w t)
    (h : W.Lower (fun g ↦ t g v)) (x : X) :
    ∃ f ∈ Rapid dg w, ∀ L : X →L[ℂ] ℂ, L x = ∫ g, f g * L (t g v) ∂dg := by
  let : Module ℝ X := Module.compHom X (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  let : LocallyConvexSpace ℝ X :=
    (PolynormableSpace.withSeminorms ℂ X).toLocallyConvexSpace
  have hr : ∀ f ∈ Rapid dg w, ∃ y, Decay.Represents dg (fun g ↦ t g v) f y := by
    intro f hf
    have hi := rapid_summable ht hm hf v
    refine ⟨hi.integral,fun L ↦ ?_⟩
    simpa only [map_smul,smul_eq_mul] using hi.represents L
  obtain ⟨b,f,y,hs,hf,hb,h₀,hlim,he⟩ := W.series (W.controlled (ht v) h hr) x
  refine ⟨_,W.rapid hs hf hb,fun L ↦ ?_⟩
  obtain ⟨m,C,hC⟩ := hm v (testNorm L) (testNorm_continuous L)
  have hi := (W.sum_coeff hs hf hb (L.continuous.comp (ht v)) (m := m) (C := C) hC).tendsto_sum_nat
  apply tendsto_nhds_unique _ hi
  have hl := (L.continuous.tendsto _).comp hlim
  have ht' : Tendsto (fun n ↦ L x - L (y n)) atTop (𝓝 (L x)) := by
    simpa only [Function.comp_def,map_zero,sub_zero] using
      (tendsto_const_nhds (x := L x)).sub hl
  apply ht'.congr'
  refine Eventually.of_forall fun n ↦ ?_
  change L x - L (y n) = ∑ k ∈ Finset.range n, ∫ g, f k g * L (t g v) ∂dg
  rw [← h₀,← Finset.sum_range_sub' (fun j ↦ L (y j))]
  exact Finset.sum_congr rfl fun j _ ↦ (map_sub L _ _).symm.trans ((he j L).2)

theorem generated {K : Type*} {i : K → G} (ht : ∀ x, Continuous fun g ↦ t g x)
    (hm : Moderate w t) (h : W.Lower (fun g ↦ t g v)) (hv : FiniteOrbit i t v) :
    Generated dg (Rapid dg w) t (FiniteOrbit i t) := by
  intro x
  obtain ⟨f,hf,hx⟩ := W.reproduce ht hm h x
  exact ⟨1,fun _ ↦ f,fun _ ↦ v,fun _ ↦ hf,fun _ ↦ hv,fun L ↦ by simpa using hx L⟩

end BMSZ.Analysis.StarExact.Decay.Weight
