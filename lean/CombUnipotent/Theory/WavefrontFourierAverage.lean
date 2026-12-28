import CombUnipotent.Theory.WavefrontFourierAveraging

/-! # The transform of the compact average on the real Levi algebra -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (hp : Isotropic C P)

variable (κ : Measure C.compactGroup) [IsFiniteMeasure κ]
    (η : Measure (realBlocks hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure]

theorem slice_transform {φ ψ : 𝓢(Chart V,ℂ)}
    (h : Related hp (verticalMeasure κ ν) φ ψ) (x : realBlocks hp) :
    complexTransform (realBlocks hp) η ψ x.val =
      ∫ k, (∫ p, φ (compactConj k (p.1.val + p.2.val)) *
        phase (leviPhase hp p.1 x) ∂η.prod ν) ∂κ := by
  refine Eq.trans ?_ ((switch_integral (fullSlice_integrable hp κ η ν φ x)).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    have he := h _ y.prop
    rw [slice,verticalMeasure,integral_map_equiv] at he
    simp only [fullSlice,integral_mul_const,he]
    rfl
  apply integral_congr_ae
  refine Eventually.of_forall fun k ↦ ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  exact congrArg (fun t ↦ φ t * phase (leviPhase hp p.1 x))
    (compactConj_prod (k,p.2) p.1.val).symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
