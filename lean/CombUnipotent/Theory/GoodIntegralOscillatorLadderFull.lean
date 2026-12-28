import CombUnipotent.Theory.GoodIntegralOscillatorLadderImage

/-! # The actual positive definite form from a real source factorization -/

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
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

variable (ha : Admissible R.dk R.native.K.subtype (residual d.ambient))
  (hd : Decomposes d k)

include h ha hd in
theorem full_spectrum : Spectrum d.ambient (Average.haar d h) where
  cont := (Average.hermitian d h).cont
  invariant g x _ y _ := (Average.hermitian d h).invariant g x y
  real x _ := by
    have he := congrArg Complex.im ((Average.hermitian d h).symm x x)
    simp only [Complex.conj_im] at he
    linarith
  positive x hx hn := by
    rw [← classes_eq (k := k) ha] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact strict_algebraic h hd hu hn

include h ph ha a in
theorem genuine_form (hf : RealFactors a) :
    UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) :=
  (full_spectrum h ha (decompose a h ph hf)).unitary

include h ph a in
theorem genuine_simple (hf : RealFactors a) (hh : FiniteHowe d.ambient) :
    Positive.Irreducible (trivialFull d.ambient) :=
  simple d.ambient hh (genuine_form a h ph
    (InductionStep.admissible (complete _) (inverse_compact _) hh.multiplicity) hf)

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
