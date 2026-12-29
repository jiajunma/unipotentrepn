import CombUnipotent.Theory.JAMSCharacter
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Differentiating a finite sum of scalar curves in the enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A curve expressed by finitely many vectors with differentiable scalar coefficients.
The second argument records its derivative at zero. This avoids putting a topology on
the enveloping algebra, which is infinite dimensional in positive Lie dimension. -/
inductive FiniteJet {V : Type} [AddCommGroup V] [Module ℂ V] : (ℂ → V) → V → Prop where
  | const (v : V) : FiniteJet (fun _ ↦ v) 0
  | add {p q : ℂ → V} {u v : V} (hp : FiniteJet p u) (hq : FiniteJet q v) :
      FiniteJet (fun t ↦ p t + q t) (u + v)
  | smul {p : ℂ → V} {u : V} {a : ℂ → ℂ} {b : ℂ}
      (ha : HasDerivAt a b 0) (hp : FiniteJet p u) :
      FiniteJet (fun t ↦ a t • p t) (b • p 0 + a 0 • u)

end BMSZ.Theory.Paper.JAMS.Family
