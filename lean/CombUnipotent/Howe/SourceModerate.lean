import CombUnipotent.Howe.SourcePhase

/-! # Smooth moderate growth for both restrictions of the oscillator -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace RadialGrowth
open scoped NNReal


open Real Weights

variable {l : ℕ}

theorem source_frame_control (p : Seminorm ℂ (Model l)) (hp : Continuous p) :
    ∃ (k : ℕ) (q : Seminorm ℂ (Model l)), Continuous q ∧
      ∀ {n m c z z' : ℕ} {t : Coord m} {T : Implementer l}
      (_F : Implementer.Frame (CompactFrame.oscillator l).atPoint T c z z' (0 : Coord n) t)
      (x : Model l), p (T.op x) ≤ exp (mass t) ^ (c*(2*c*n+z)*k) * q x := by
  obtain ⟨r,hr,hr'⟩ := compact_control p hp
  obtain ⟨a,s,hs,hs'⟩ := scale_control r hr
  obtain ⟨q,hq,hq'⟩ := compact_control s hs
  refine ⟨a,q,hq,fun {n m c z z' t T} F x ↦ ?_⟩
  obtain ⟨ζ,hζ,he⟩ := F.operator
  have hm : ∑ i, F.w i = ((c*(2*c*n+z) : ℕ) : ℝ) * mass t := by
    rw [F.pair.left_zero F.sa F.sb.dual,Fintype.card_fin,Nat.cast_mul]
  let O := CompactFrame.oscillator l
  have hu := hr' F.j⁻¹ ((O.atPoint F.j).op (T.op x))
  rw [← O.mul,inv_mul_cancel,O.one,he,map_smul_eq_mul,hζ,one_mul] at hu
  refine (hu.trans (hs' F.w F.pair.nonneg _)).trans ?_
  rw [hm,exp_natCast_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_left (hq' _ _) (by positivity)

end RadialGrowth
end BMSZ.Analysis.Symplectic

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Symplectic.RadialGrowth Heisenberg
attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem source_uniform : Uniform (weight A.native.coord) P.sourceOperators := by
  intro p hp
  obtain ⟨k,q,hq,hu⟩ := source_frame_control p hp
  refine ⟨S.sig.copies*(2*S.sig.copies*S.sig.rank+S.sig.zeroWeights)*k,q,hq,fun g x ↦ ?_⟩
  have h := (P.model.frames P.dual).frames (1,g)
  change Nonempty (Implementer.Frame (CompactFrame.oscillator P.dim).atPoint
    (P.ω.atPoint (1,g)) S.sig.copies S.sig.zeroWeights A.sig.zeroWeights
    (S.native.coord 1) (A.native.coord g)) at h
  rw [S.native.defining.data.identity] at h
  exact hu h.some x

theorem source_moderate : SmoothModerate A P.sourceOperators := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_,?_,P.source_oscillator_smooth,
    P.source_uniform⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  exact fun w ↦ (P.ω.strong w).comp (continuous_const.prodMk continuous_id)

theorem target_moderate : SmoothModerate S P.targetOperators := by
  refine ⟨inferInstance,inferInstance,inferInstance,P.source_moderate.complete,?_,
    P.oscillator_smooth,oscillator P.model P.dual⟩
  exact fun w ↦ (P.ω.strong w).comp (continuous_id.prodMk continuous_const)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
