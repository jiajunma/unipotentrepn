import Mathlib.RingTheory.SimpleModule.Basic
import CombUnipotent.Annihilator.Inner

/-! # The two representation-theoretic statements needed to start the matching -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory
open scoped Classical

/-- A simple quotient as a module over the associative algebra. -/
structure SimpleImage {R : Type} [Ring R] [Algebra ℂ R] (M : Fibre R) where
  Q : Fibre R
  simple : Q.Simple
  q : M.V →ₗ[ℂ] Q.V
  surj : Function.Surjective q
  linear (r v) : q (M.d r v) = Q.d r (q v)

/-- A purely algebraic assertion. No real group occurs in this statement. -/
def SimpleQuotients (R : Type) [Ring R] [Algebra ℂ R] : Prop :=
  ∀ M : Fibre R, Nontrivial M.V → Generated M → Nonempty (SimpleImage M)

/-- Primitivity for an irreducible Harish-Chandra module with an exact
central character. The real-group hypotheses enter through S. -/
def HCPrimitive {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    (S : RealSetting F) : Prop :=
  ∀ X : HCModule S, X.Simple → ∀ χ : TypeAPacket.Character D.U,
    TypeAPacket.Over χ X.M.ann → PrimitiveAt χ X.M.ann

end BMSZ.Counting.Continuation.AV
