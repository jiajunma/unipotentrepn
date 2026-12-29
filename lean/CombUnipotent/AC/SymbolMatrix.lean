import CombUnipotent.AC.DefiningTrace
import CombUnipotent.AC.OrderedSymbol

/-! # The polynomial matrix for the PBW power traces -/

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

def variableOf (a : matrixLie Q) : Coordinate (pbw Q).V :=
  ((coordinates (pbw Q)).choose_spec ((enveloping (matrixLie Q)).gen a)).choose

theorem variableOf_spec (a : matrixLie Q) :
    (coordinates (pbw Q)).choose (variableOf a) = (enveloping (matrixLie Q)).gen a :=
  ((coordinates (pbw Q)).choose_spec ((enveloping (matrixLie Q)).gen a)).choose_spec

def letters (Q : ClassicalSpace V) : Matrix (Fin d) (Fin d) (Poly (pbw Q).V) :=
  Matrix.of fun i j ↦ MvPolynomial.X (variableOf (entry e Q i j))

theorem power_symbol (Q : ClassicalSpace V) (n : ℕ) (i j : Fin d) :
    HasSymbol (pbw Q) n ((generators e Q ^ n) i j) ((letters e Q ^ n) i j) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    split
    · exact HasSymbol.one _
    · exact HasSymbol.zero _ _
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    refine HasSymbol.sum fun k ↦ ?_
    exact (ih k).letter _ _ (variableOf_spec (entry e Q i k))

def polynomial (Q : ClassicalSpace V) (n : ℕ) : Poly (pbw Q).V :=
  Matrix.trace (letters e Q ^ n)

theorem ordered_symbol (Q : ClassicalSpace V) (n : ℕ) :
    HasSymbol (pbw Q) n (ordered e Q n) (polynomial e Q n) :=
  HasSymbol.sum (fun i ↦ power_symbol e Q n i i)

theorem letter_values (l : Dual ℂ (pbw Q).V) :
    (letters e Q).map (MvPolynomial.eval (l.comp (coordinates (pbw Q)).choose)) =
      LinearMap.toMatrix e e (matrix Q (l.comp (enveloping (matrixLie Q)).gen)) := by
  ext i j
  rw [Matrix.map_apply,letters,Matrix.of_apply,MvPolynomial.eval_X,
    LinearMap.comp_apply,variableOf_spec]
  exact evaluate e (l.comp (enveloping (matrixLie Q)).gen) i j

theorem polynomial_value (n : ℕ) (l : Dual ℂ (pbw Q).V) :
    MvPolynomial.eval (l.comp (coordinates (pbw Q)).choose) (polynomial e Q n) =
      LinearMap.trace ℂ V (matrix Q (l.comp (enveloping (matrixLie Q)).gen) ^ n) := by
  rw [polynomial,AddMonoidHom.map_trace,Matrix.map_pow,letter_values,LinearMap.toMatrix_pow,
    ← LinearMap.trace_eq_matrix_trace]

end BMSZ.AC.PowerTraces
