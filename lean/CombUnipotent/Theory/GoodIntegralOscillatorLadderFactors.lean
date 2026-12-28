import CombUnipotent.Theory.GoodIntegralOscillatorLadderMinimal

/-! # Positive diagonal entries and vanishing mixed terms after compact rotations -/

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


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

variable {N : Submodule ℂ (Model n)} {T : Implementer n}

structure Rotates (N : Submodule ℂ (Model n)) (T : Implementer n) : Prop where
  homogeneous : ∀ r, ∀ x ∈ grade n r, T.op x ∈ grade n r
  congruent : ∀ x, T.op x - x ∈ N

theorem Rotates.fixed (h : Rotates N T) {r : ℕ} {u : Model n} (hu : Minimal N r u) :
    T.op u = u :=
  hu.fixed (h.homogeneous r u hu.homogeneous) (h.congruent _) (T.iso u u)

structure Factors (N : Submodule ℂ (Model n)) (T : Implementer n) where
  a : Implementer n
  l : Implementer n
  r : Implementer n
  left : Rotates N l
  right : Rotates N r
  product : ∀ x, T.op x = l.op (a.op (r.op x))
  step : Step a.op.toContinuousLinearMap
  relation : ∀ m, ∀ w ∈ grade n m,
    quadratic step.B step.t up w ∈ smaller N (m+1+1)

namespace Factors

variable (D : Factors N T) {u v : Model n} {r s : ℕ}

theorem remove (hu : Minimal N r u) (hv : Minimal N s v) :
    Heisenberg.pairing (T.op u) v = Heisenberg.pairing (D.a.op u) v := by
  rw [D.product,D.right.fixed hu]
  exact (congrArg (Heisenberg.pairing _) (D.left.fixed hv).symm).trans (D.l.iso _ _)

theorem good (hu : Minimal N r u) : D.step.good u :=
  hu.harmonic _ _ D.relation

include D

theorem diagonal (hu : Minimal N r u) : Positive.Nonnegative (Heisenberg.pairing (T.op u) u) := by
  rw [D.remove hu hu]
  exact D.step.diagonal hu.homogeneous (D.good hu)

theorem mixed (hu : Minimal N r u) (hv : Minimal N s v) (hlt : s < r) :
    Heisenberg.pairing (T.op u) v = 0 := by
  rw [D.remove hu hv]
  exact D.step.mixed hu.homogeneous (D.good hu) hv.homogeneous hlt

end Factors

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
