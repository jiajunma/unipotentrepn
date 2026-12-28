import CombUnipotent.Theory.WavefrontExponentialFibre

/-! # Fubini on the actual compact and nilpotent parameter spaces -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace ExponentialFibre

variable (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure] (x : Chart V)
  {f : Chart V → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)

include hf hs

theorem integrable :
    Integrable (fun z ↦ f (argument x z)) ((compactHaar C).prod dR) :=
  (hf.comp (continuous_argument x)).integrable_of_hasCompactSupport (supported x hs)

theorem integral :
    (∫ v, f (act x v) ∂verticalMeasure (compactHaar C) dR) =
      ∫ k, ∫ y, f (argument x (k,y)) ∂dR ∂compactHaar C := by
  rw [verticalMeasure,integral_map_equiv]
  exact integral_prod _ (integrable dR x hf hs)

theorem reverse :
    (∫ v, f (act x v) ∂verticalMeasure (compactHaar C) dR) =
      ∫ y, ∫ k, f (argument x (k,y)) ∂compactHaar C ∂dR := by
  rw [verticalMeasure,integral_map_equiv]
  exact integral_prod_symm _ (integrable dR x hf hs)

theorem compact_integrable :
    Integrable (fun k ↦ ∫ y, f (argument x (k,y)) ∂dR) (compactHaar C) :=
  (integrable dR x hf hs).integral_prod_left

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
