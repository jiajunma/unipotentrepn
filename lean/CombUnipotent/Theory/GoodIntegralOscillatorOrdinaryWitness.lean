import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTransfer

/-! # Transport of the ordinary test between normalized realizations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

theorem Criterion.finite {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
    (h : Criterion Ω) : FiniteHowe Ω := by
  unfold Criterion at h
  split at h
  · exact h.1
  obtain ⟨hl,hu,⟨T⟩⟩ := h
  exact ⟨hl,T.finite,hu⟩

namespace Problem

variable {P : Problem}

/-- One model suffices. The other choices of polarization and compatible
standard splitting are compared using the normalized oscillator. -/
theorem ordinary_iff :
    P.Ordinary ↔ ∃ W : OscillatorChoice.Standard P.R P.S, FiniteHowe W.Ω := by
  constructor
  · intro h
    obtain ⟨n,Ω,⟨d⟩,hn⟩ := P.r.oscillator P.s P.appears.matching
    exact ⟨⟨n,Ω,d,P.r,P.s,hn⟩,h n Ω d hn⟩
  rintro ⟨W,hw⟩ n Ω d hn
  let V : OscillatorChoice.Standard P.R P.S := ⟨n,Ω,d,P.r,P.s,hn⟩
  obtain ⟨T,_,h⟩ := W.equivalent V P.appears.matching
  exact OrdinaryTransfer.transfer T h hw

theorem Model.ordinary (h : P.Model) : P.Ordinary := by
  obtain ⟨n,Ω,⟨d⟩,hn,hc⟩ := h
  exact ordinary_iff.mpr ⟨⟨n,Ω,d,P.r,P.s,hn⟩,hc.finite⟩

end Problem
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
