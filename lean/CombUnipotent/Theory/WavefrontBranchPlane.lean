import CombUnipotent.Theory.WavefrontBranchProjector

/-! # Continuity of the translated plane in projector coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

open scoped ComplexInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace H]

theorem translated_plane (S : Submodule ℂ E) (a : H → E ≃ₗ[ℂ] E)
    (ha : Continuous (fun p : H × E ↦ a p.1 p.2))
    (hb : Continuous (fun p : H × E ↦ (a p.1).symm p.2)) :
    Continuous fun h ↦ (S.map (a h).toLinearMap).starProjection := by
  refine continuous_of_compact_graph (isCompact_closedBall 0 1) _ (fun _ ↦ ?_) ?_
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact projector_bound _
  simp only [projector_characterization,Set.ofPred_forall,Set.ofPred_and]
  apply isClosed_iInter
  intro x
  have hc : Continuous (fun p : H × (E →L[ℂ] E) ↦ p.2 x) :=
    continuous_snd.clm_apply continuous_const
  refine ((S.isClosed_of_finiteDimensional).preimage
    (hb.comp (continuous_fst.prodMk hc))).inter ?_
  apply isClosed_iInter
  intro w
  exact isClosed_eq ((continuous_const.sub hc).inner
    (ha.comp (continuous_fst.prodMk continuous_const))) continuous_const

end BMSZ.Theory.WavefrontRow.Incidence.Germs
