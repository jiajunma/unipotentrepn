import CombUnipotent.Theory.WavefrontExponentialFubini

/-! # Passage through the compact cover with its probability normalization -/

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

variable (κ : p.K → C.compactGroup)
    (h : MeasurePreserving κ p.dk (compactHaar C))
    (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure] (x : Chart V)
    {f : Chart V → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)

include h hf hs

theorem compact :
    (∫ k, ∫ y, f (argument x (κ k,y)) ∂dR ∂p.dk) =
      ∫ v, f (act x v) ∂verticalMeasure (compactHaar C) dR := by
  rw [integral dR x hf hs]
  have a := (compact_integrable dR x hf hs).aestronglyMeasurable
  have m := h.map_eq
  have e : (∫ k, ∫ y, f (argument x (k,y)) ∂dR ∂p.dk.map κ) =
      (∫ k, ∫ y, f (argument x (κ k,y)) ∂dR ∂p.dk) :=
    integral_map h.measurable.aemeasurable (by rw [m]; exact a)
  rwa [m,eq_comm] at e

theorem compact_const (c : ℂ) :
    (∫ k, c * ∫ y, f (argument x (κ k,y)) ∂dR ∂p.dk) =
      c * ∫ v, f (act x v) ∂verticalMeasure (compactHaar C) dR := by
  rw [integral_const_mul, compact κ h dR x hf hs]

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
