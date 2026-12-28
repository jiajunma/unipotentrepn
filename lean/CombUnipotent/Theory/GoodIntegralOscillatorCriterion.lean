import CombUnipotent.Theory.GoodIntegralOscillatorType

/-! # Lemma 7.9(e) at a unitary inducing parameter, including nonvanishing -/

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

structure Test (Ω : Oscillator (R.G × S.G) n) extends Functional Ω where
  P : Subgroup R.G
  α : P →* ℂ
  flag : Flag R α
  stabilizer : toFunctional.Covariant α
  types : toFunctional.Sees
  vacuum : ev (Vacuum.vector n) ≠ 0

def Unitarizable (Ω : Oscillator (R.G × S.G) n) :=
  ∃ B : Positive.Form (Space Ω), UnitaryForm (fun g ↦ residual Ω g) B

namespace Test

variable (T : Test Ω)
include T

theorem vector : proj (Symplectic.source Ω) (Vacuum.vector n) ≠ 0 := by
  intro h
  exact T.vacuum ((congrArg T.value h).trans (map_zero T.value))

theorem unitarizable : Unitarizable Ω :=
  ⟨_,T.unitary T.flag T.stabilizer (T.detects T.types)⟩

theorem finite : IrreducibleMultiplicity R.native.K.subtype (residual Ω) :=
  T.multiplicity (T.injective (T.detects T.types) (T.stable T.stabilizer T.flag.decompose))

theorem lemma_7_9_e (hf : ACC (residual Ω)) (hh : Howe (residual Ω)) :
    Nontrivial (Space Ω) ∧ Unitarizable Ω ∧ Positive.Irreducible (trivialFull Ω) :=
  ⟨⟨_,_,T.vector⟩,T.unitarizable,T.simple T.flag T.stabilizer (T.detects T.types) hf hh⟩

end Test
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
