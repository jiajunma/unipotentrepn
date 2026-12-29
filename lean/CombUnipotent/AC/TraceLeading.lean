import CombUnipotent.AC.SymbolMatrix

/-! # The shifted PBW zero-set criterion for power traces -/

noncomputable section
namespace BMSZ.AC.PowerTraces
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit Symbols
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}

open ClassicalOrbit UniversalEnvelopingAlgebra

variable {d : ℕ} (e : Basis (Fin d) ℂ V)

/-- Issue 248. Evaluate the top term at every first-layer covector.
The vanishing assertion only needs a single relation in the ideal. -/
def Leading (Q : ClassicalSpace V) : Prop :=
  ∀ n : ℕ, 0 < n →
    HasSymbol (pbw Q) n (ordered e Q n) (polynomial e Q n) ∧
    (∀ l : Dual ℂ (pbw Q).V,
      MvPolynomial.eval (l.comp (coordinates (pbw Q)).choose) (polynomial e Q n) =
        LinearMap.trace ℂ V (matrix Q (l.comp (enveloping (matrixLie Q)).gen) ^ n)) ∧
    ∀ (J : TwoSidedIdeal (algebra Q)) (t : ℂ), ordered e Q n - algebraMap ℂ _ t ∈ J →
      ∀ ξ ∈ (enveloping (matrixLie Q)).variety J, LinearMap.trace ℂ V (matrix Q ξ ^ n) = 0

theorem leading (Q : ClassicalSpace V) : Leading e Q := by
  intro n hn
  refine ⟨ordered_symbol e Q n,polynomial_value e n,?_⟩
  rintro J t hj ξ ⟨l,rfl,hl⟩
  rw [← polynomial_value e n l]
  exact hl _ ((ordered_symbol e Q n).shift hn t (J := J.asIdeal) hj)

end BMSZ.AC.PowerTraces
