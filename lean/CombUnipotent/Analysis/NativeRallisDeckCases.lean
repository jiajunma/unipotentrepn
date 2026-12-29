import CombUnipotent.Analysis.NativeRallisDeckTwo

/-! # Class and measurement comparison on every doubling test -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open MeasureTheory
open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

open BMSZ.Theory.GoodIntegral OscillatorChoice.Rallis Family Family.SiegelFactors

theorem uniform_sub {X : Type} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] (N : Submodule ℂ X) : IsUniformAddGroup N :=
  .comap N.toAddSubgroup.subtype

attribute [local instance] uniform_sub

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} (c : QuotientDual.Paired π σ B)

abbrev sourceCover : P.A.CoverData := (P.family.phase P.factors.k).source

theorem test (i : Cases P.s P.xs) : TrivialOnKernel (P.family.γ i) :=
  determinant_test _ (character_at P.family i (ambient_tests P))

variable (T : P.family.Iterates π B μ)
  (T' : P.family.Iterates (action (sourceCover P) π) (pair π σ B) μ)

include c

theorem second_class (i : Cases P.s P.xs) (v : MarkedCycle) :
    secondClass P T i v ↔ secondClass P T' i v :=
  second_classes (P.family.d i) (P.family.phase i) (P.family.γ i) (T i) (T' i) (test P i) c _ v

include T T' in
theorem measurements (v : MarkedCycle) (a b : Signs × Bool → Three) :
    P.family.Measurements π B μ v a b ↔
      P.family.Measurements (action (sourceCover P) π) (pair π σ B) μ v a b := by
  constructor
  · intro h i
    obtain ⟨I,hi,hj⟩ := h i
    exact ⟨T' i,
      (first_reading _ (P.family.phase i) _ I (T' i) (test P i) c _ _ _).mp hi,
      (second_reading _ (P.family.phase i) _ I (T' i) (test P i) c _ _ _).mp hj⟩
  intro h i
  obtain ⟨J,hi,hj⟩ := h i
  exact ⟨T i,
    (first_reading _ (P.family.phase i) _ (T i) J (test P i) c _ _ _).mpr hi,
    (second_reading _ (P.family.phase i) _ (T i) J (test P i) c _ _ _).mpr hj⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
