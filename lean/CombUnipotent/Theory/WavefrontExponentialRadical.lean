import CombUnipotent.Theory.WavefrontExponentialCompact

/-! # Additive Haar conversion on a single radical fibre -/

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

attribute [local instance] CharacterSpace.Parabolic.measK CharacterSpace.Parabolic.measN

variable {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}

/-- In the radical coordinate the pullback of the normal subgroup's Haar measure
has a constant density. This calculation is valid for the logarithm on any cover. -/
theorem radical (dR : Measure (realRadical C P)) (x : Chart V) (k : C.compactGroup)
    (u : p.N → realRadical C P) (r : ℝ≥0) (a : ℂ)
    (hu : Measurable u) (h : p.dn.map u = r • dR) (f : Chart V → ℂ) (hf : Continuous f) :
    (∫ n, a * f (argument x (k,u n)) ∂p.dn) =
      (a * (r : ℂ)) * ∫ y, f (argument x (k,y)) ∂dR := by
  have hh : Continuous (fun y : realRadical C P ↦ f (argument x (k,y))) :=
    hf.comp ((continuous_argument x).comp (continuous_const.prodMk continuous_id))
  have e := integral_map hu.aemeasurable
    (hh.aestronglyMeasurable (μ := p.dn.map u))
  rw [h, integral_smul_nnreal_measure] at e
  rw [integral_const_mul, ← e, mul_assoc]
  simp only [NNReal.smul_def, Complex.real_smul]

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
