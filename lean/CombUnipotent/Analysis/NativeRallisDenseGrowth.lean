import CombUnipotent.Analysis.NativeRallisDenseUpper

/-! # Growth of the scalar Rallis summands on the doubled group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors CW.Images
open Theory.SiegelFrobenius
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

namespace RallisRange
open RadialGrowth

theorem scalar_growth {S A U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n) :
    Moderate (weight R.native.coord) (residual d.ambient) := by
  have hm : R.sig.copies = S.sig.copies := by
    exact_mod_cast (show (R.sig.copies : ℝ) = S.sig.copies by
      rw [R.sig.copies_eq,S.sig.copies_eq,d.signature.mult,d.src,Kind.dual_mult])
  have ho : RadialGrowth.Uniform (weight R.native.coord) (Symplectic.target d.ambient).act := by
    intro p hp
    obtain ⟨k,q,hq,hu⟩ := frame_control p hp
    refine ⟨R.sig.copies*(2*R.sig.copies*S.sig.rank+S.sig.zeroWeights)*k,q,hq,fun g x ↦ ?_⟩
    have h := (d.D₀.equalFrames hm).frames (g,1)
    change Nonempty (Implementer.Frame (CompactFrame.oscillator n).atPoint
      (d.ambient.atPoint (g,1)) R.sig.copies R.sig.zeroWeights S.sig.zeroWeights
      (R.native.coord g) (S.native.coord 1)) at h
    rw [S.native.defining.data.identity] at h
    exact hu h.some x
  let N := relations (Symplectic.source d.ambient)
  exact ho.transfer N.mkQL N.mkQ_surjective (fun _ _ ↦ rfl)

theorem upper_growth (P : SiegelProblem) :
    Moderate (weight P.R.native.coord) (piAct P.family.action) :=
  RadialGrowth.sum (weight_one _) (fun i ↦ RadialGrowth.twist
    (scalar_growth (P.family.d i)) (P.family.χ i).val (P.family.χ i).unit)

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
