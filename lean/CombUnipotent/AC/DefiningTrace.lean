import CombUnipotent.AC.SkewTraceForm
import CombUnipotent.Annihilator.TraceCentral

/-! # Central power traces with the prescribed matrix coefficients -/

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

def defining (Q : ClassicalSpace V) : Fibre (data Q).U where
  V := V
  d := lift ℂ (matrixLie Q).incl

/-- The element of the skew Lie algebra dual to a matrix coefficient. -/
def entry (Q : ClassicalSpace V) (i j : Fin d) : matrixLie Q :=
  (traceEquiv Q).symm (Arrays.coefficient (D := data Q) (M := defining Q) e i j)

theorem trace_entry (x : matrixLie Q) (i j : Fin d) :
    traceEquiv Q (entry e Q i j) x = LinearMap.toMatrix e e x.val i j := by
  rw [entry,LinearEquiv.apply_symm_apply]
  change e.coord i (lift ℂ (matrixLie Q).incl (ι ℂ x) (e j)) = _
  rw [lift_ι_apply,LinearMap.toMatrix_apply]
  rfl

theorem evaluate (ξ : Dual ℂ (matrixLie Q)) (i j : Fin d) :
    ξ (entry e Q i j) = LinearMap.toMatrix e e (matrix Q ξ) i j := by
  let x := (traceEquiv Q).symm ξ
  exact (LinearMap.congr_fun ((traceEquiv Q).apply_symm_apply ξ) _).symm.trans
    ((trace_symmetric x _).trans (trace_entry e x i j))

def generators (Q : ClassicalSpace V) : Matrix (Fin d) (Fin d) (algebra Q) :=
  Matrix.of fun i j ↦ ι ℂ (entry e Q i j)

/-- Matrix multiplication takes place in the noncommutative enveloping
algebra, before application of the diagonal sum. -/
def ordered (Q : ClassicalSpace V) (n : ℕ) : algebra Q :=
  Matrix.trace (generators e Q ^ n)

/-- Issue 247 for every finite basis indexed by Fin, including the empty basis. -/
def Central (Q : ClassicalSpace V) : Prop :=
  ∀ n : ℕ, ordered e Q n ∈ Subalgebra.center ℂ (algebra Q)

theorem central (Q : ClassicalSpace V) : Central e Q :=
  fun n ↦ Arrays.trace_central (M := defining Q) (traceForm Q) e n

end BMSZ.AC.PowerTraces
