import CombUnipotent.Howe.TransposeChains
import CombUnipotent.Howe.ReciprocalSource
import CombUnipotent.Theory.GoodIntegralCompactExistence

/-! # Reduction of scalar generators to natural characters -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Analysis.SectionTen BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact MeasureTheory
open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Classical ComplexConjugate
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open
open BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
set_option maxHeartbeats 2500000
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW

/-- On any one plane every reciprocal realization inherits both chain conditions from the natural case. -/
theorem chains_of_natural {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ ξ : u.frame.native.large →* ℂ} {L : Sections R}
    (b : ScalarSection u ξ L) (n : u.frame.native.Natural ψ)
    (c : ξ = ψ ∨ ξ = reciprocal ψ)
    (h : ∀ {Y : Sections R}, ScalarSection u ψ Y →
      ACC Y.τ ∧ WellFounded ((· < ·) : Invariant Y.τ → _ → Prop)) :
  ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  rcases c with e | e
  · subst ξ
    exact h b
  · subst ξ
    obtain ⟨Y, ⟨S⟩⟩ := Directional.normalized_exists u ψ n.continuous
    obtain ⟨M, p⟩ := reciprocal_source S b n.continuous
    exact CompactSource.transpose_chains (t := L.τ) (r := Y.τ) (i := R.native.K.subtype) (M := M) (dk := R.dk) p (h S).1 (h S).2

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
