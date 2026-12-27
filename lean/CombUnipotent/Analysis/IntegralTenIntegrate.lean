import CombUnipotent.Analysis.IntegralTenTheta

/-! # The coefficient integral supplying the next stage -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

/-- Both relevant oscillator actions, and the spectral transfer
on their invariant centers, before choosing a vector in the source. -/
structure Central where
  w : S.R →ₐ[ℂ] Module.End ℂ (Model T.l)
  w' : A.R →ₐ[ℂ] Module.End ℂ (Model T.l)
  left : Compatible S.dirs (Symplectic.target T.Ω).act w
  right : Compatible A.dirs (rightAction T.Ω) w'
  op : Antipode A.dirs
  transpose : A.center.Transpose op
  transfer : Przebinda S.center A.center w w'

theorem central (D : T.Central)
    (h : Infinitesimal X.d A.center.incl (A.center.character A.rows)) :
    Infinitesimal T.d S.center.incl (S.center.character S.rows) := by
  rw [T.descent.rows]
  exact lemma_10_7_twisted T.descent.delete D.transfer D.transpose T.compat X.compat
    D.left D.right A.neg A.add T.before_sq h

variable (b : Witness X)

/-- This record contains only the defining integral and its seminorm data. -/
structure Integral where
  p : Seminorm ℂ (CompletedTensor X.E (Model T.l))
  q : Seminorm ℂ (CompletedTensor b.U (Model T.l))
  c : ℝ
  matrix : MatrixIntegral A.dg (coefficients T.input b.pair)
    (fun g ↦ T.Ω.coeff (1,g)) p q c

abbrev quotient (Λ : T.Integral b) := integralLift T.Ω T.after Λ.matrix

theorem bound_input :
    Bounded A.native.geometry A.sig.kind.mult A.order A.native.profile T.input b.pair :=
  (T.before.bounded X.π b.pair).mpr b.bound

theorem integral_exists (ha : Predecessor A) : Nonempty (T.Integral b) := by
  obtain ⟨p,q,c,I,_⟩ := A.native.native_bounded A.dg (twist_unitary T.before b.form)
    (T.before.strong X.π X.strong) b.dense (T.bound_input b) S.native T.pair (T.descent.growth ha)
  exact ⟨p,q,c,I⟩

theorem positive_bound (ha : Predecessor A) (Λ : T.Integral b) :
    OscillatorLift T.Ω T.input b.conjugation Λ.matrix ∧
    Bounded S.native.geometry S.sig.kind.mult S.order S.native.profile
      ((Symplectic.target T.Ω).onQuotient Λ.matrix) (Pairing.reduce Λ.matrix.form) := by
  rw [T.descent.order]
  exact A.native.native_specified A.dg (twist_unitary T.before b.form)
    (T.before.strong X.π X.strong) b.dense (T.bound_input b) S.native T.pair (T.descent.growth ha)
    Λ.matrix

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
