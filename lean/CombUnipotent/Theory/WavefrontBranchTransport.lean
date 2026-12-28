import CombUnipotent.Theory.WavefrontBranchFrames
import CombUnipotent.Theory.WavefrontBranchOpen

/-! # Continuity of both group actions on each actual flag -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

theorem framed_continuous {H : Type} [TopologicalSpace H] (g : H → V ≃ₗ[ℂ] V)
    (h : Continuous (fun x ↦ chart (g x).toLinearMap)) :
    Continuous (fun p : H × Frame V ↦ framedEquiv (g p.1) p.2) := by
  have h' : Continuous (fun p : H × Frame V ↦ framedOperator (chart (g p.1).toLinearMap) p.2) :=
    ((framedOperator (V := V)).continuous_of_finiteDimensional.comp (h.comp continuous_fst))
      |>.clm_apply continuous_snd
  simpa only [framed_action] using h'

attribute [local instance] flagTopology

theorem flag_continuous {H : Type} [TopologicalSpace H] (g : H → V ≃ₗ[ℂ] V)
    (h : Continuous (fun x ↦ chart (g x).toLinearMap))
    (hi : Continuous (fun x ↦ chart (g x).symm.toLinearMap)) (Q : Submodule ℂ V) :
    Continuous (fun x ↦ Q.map (g x).toLinearMap) := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def,framed_plane]
  exact (frameChart (V := V)).continuous_of_finiteDimensional.comp
    (translated_plane (Q.map frame.toLinearMap) (fun x ↦ framedEquiv (g x)) (framed_continuous g h)
      (framed_continuous (fun x ↦ (g x).symm) hi))

attribute [local instance] groupTopology groupTopologicalGroup
attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

theorem real_flag_continuous (C : ClassicalSpace V) (Q : Submodule ℂ V) :
    Continuous (fun g : C.realGroup ↦ Q.map g.val.toLinearMap) :=
  flag_continuous _ (group_embedding C).continuous
    ((group_embedding C).continuous.comp continuous_inv) Q

theorem compact_flag_continuous (C : ClassicalSpace V) (Q : Submodule ℂ V) :
    Continuous (fun g : C.compactGroup ↦ Q.map g.val.toLinearMap) :=
  flag_continuous _ (compact_embedding C).continuous
    ((compact_embedding C).continuous.comp continuous_inv) Q

end BMSZ.Theory.WavefrontRow.Incidence.Germs
