import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalSimple

/-! # The lower-family model condition reduces to irreducibility -/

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


namespace Orbital
open ClassicalGroup.Family SiegelFrobenius
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {r κ : ℕ}
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

theorem spectrum {S R : ClassicalGroup} {Ω : Oscillator (R.G × S.G) n}
    {B : Positive.Form (Space Ω)} (hb : UnitaryForm (fun g ↦ residual Ω g) B) :
    Spectrum Ω B where
  cont := hb.continuous
  invariant g x _ y _ := hb.invariant g x y
  real x _ := by
    have he := congrArg Complex.im (hb.hermitian x x)
    simp only [Complex.conj_im] at he
    linarith
  positive x _ := hb.positive x

include h ph in
theorem model (he : Appearing S.sig R.sig) (hs : S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar)
    (D : SiegelSeed.Frame R.space) {H : Subgroup R.G} {α : H →* ℂ}
    (T : Distribution d (UnitaryCharacter.trivial _) α)
    (hd : ∀ g : R.G, ∃ p : H, ∃ k, g = p.val * R.native.K.subtype k)
    (hi : Positive.Irreducible (trivialFull d.ambient)) :
    (Problem.mk S R ph.middle ph.large he).Model := by
  refine ⟨n,d.ambient,⟨d.D₀⟩,ph.ambient.normalized _ _ he.matching,?_⟩
  change Criterion d.ambient
  rw [Criterion,ite_eq_left hs]
  exact ⟨finite_howe T hd hi,_,spectrum (strict_of_simple h ph D hi)⟩

end Orbital

namespace LowerFamily
open ClassicalGroup.Family
variable (P : SiegelProblem) (hc : P.s = .Cstar)

theorem tests_of_simple (hi : SiegelResidual.Simple (Z P hc)) : Tests P hc := by
  intro hk j
  obtain ⟨T⟩ := SiegelBoundary.lower P hc (Z P hc) j
  exact Orbital.model (SiegelVacuum.lower (Z P hc) P.setup P.factors.k hc j)
    ((Z P hc).phase j) (problem P hc hk j).appears (.inl ((Z P hc).kind j))
    (SiegelSeed.nativeFrame P.factors.chart.frame.native) T
    P.factors.chart.frame.native.decompose (hi j)

theorem tests_iff : Tests P hc ↔ SiegelResidual.Simple (Z P hc) :=
  ⟨simple_of_tests P hc,tests_of_simple P hc⟩

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
