import CombUnipotent.Theory.GoodIntegralOscillatorSpectrum

/-! # Classical input for individual pairs in Lemma 7.9(e) -/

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

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open RootDensity ActualMargins

/-- Upper family of (7.20), and the nonzero-dimensional lower
quaternionic family of Lemma 7.9(d). The zero source is treated separately. -/
structure Appearing (s r : Signature) : Prop where
  size : 2 ≤ s.dim
  kind : r.kind = if s.kind = .M then .D else s.kind.dual
  split : r.q = r.p
  rank : r.p = half s ∨ s.kind = .Cstar ∧ r.p = s.dim + 2

theorem Appearing.matching {s r : Signature} (h : Appearing s r) :
    Fock.Matching r s := by
  apply Fock.Matching.symm
  by_cases he : s.kind = .M
  · exact Or.inr (.inl ⟨he,by rw [h.kind,ite_eq_left he]⟩)
  exact Or.inl (by rw [h.kind,ite_eq_right he])

/-- For ordinary parameters the Siegel distribution test gives the
compact multiplicity bound as well as the form. For quaternionic
parameters only the compact spectrum of the form is tested. -/
def Criterion (Ω : Oscillator (R.G × S.G) n) : Prop :=
  if S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar then
    FiniteHowe Ω ∧ ∃ B, Spectrum Ω B
  else
    ACC (residual Ω) ∧ Howe (residual Ω) ∧ Nonempty (Test Ω)

theorem Criterion.result (h : Criterion Ω) (hn : Nontrivial (Space Ω)) : Conclusion Ω := by
  unfold Criterion at h
  split at h
  · obtain ⟨hh,_,hb⟩ := h
    exact hb.result hh hn
  obtain ⟨hf,hh,⟨T⟩⟩ := h
  obtain ⟨a,b,c⟩ := T.lemma_7_9_e hf hh
  exact ⟨a,b,c⟩

/-- Only one normalized oscillator is required per single pair of
real groups. There are no embeddings or paintings in this input. -/
def ClassicalInput : Prop :=
  ∀ {S R : ClassicalGroup} (s : S.CoverData) (r : R.CoverData), Appearing S.sig R.sig →
    ∃ (n : ℕ) (Ω : Oscillator (R.G × S.G) n),
      Nonempty (DualPair R.native.defining S.native.defining Ω) ∧
      Normalized Ω r.standard.line s.standard.line ∧ Criterion Ω

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
