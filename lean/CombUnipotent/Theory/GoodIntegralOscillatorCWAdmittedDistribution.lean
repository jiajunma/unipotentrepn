import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedDensity

/-! # Uniqueness of the distribution character from its finite traces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

/-- The ordinary distribution is required to have locally finite order.
Only its normalization on left compact-finite tests is used. -/
structure TraceDistribution (X : ClassicalTests R.G) (A : Theory.Action R.G) : Prop where
  bounded : FiniteOrder (R := R) (X.trace A)
  value : ∀ φ : tests R, ∀ L : Operator A φ.val,
    X.trace A (restrict R φ) = FiniteTrace.tr L.op.toLinearMap

variable {X Y : ClassicalTests R.G}

theorem TraceDistribution.of_valid (a : Admitted R A) (h : (model X A).Valid) :
    TraceDistribution (R := R) X A :=
  ⟨finiteOrder_of_zero ((model_valid _).mp h).1.bound,
    fun φ L ↦ L.trace_rule a.1 ((model_valid _).mp h).2 φ.prop.1⟩

theorem TraceDistribution.restrict_eq (h : TraceDistribution (R := R) X A)
    (a : Admitted R A) : (X.trace A).comp (restrict R) = (characters R).trace A := by
  rw [trace_of a]
  exact LinearMap.ext fun φ ↦ h.value φ (evaluation a φ)

theorem FiniteOrder.ext {T U : testFunctions R.G →ₗ[ℂ] ℂ}
    (h : FiniteOrder T) (g : FiniteOrder U)
    (e : T.comp (restrict R) = U.comp (restrict R)) :
    T = U := by
  rw [← sub_eq_zero,sub_eq_add_neg]
  have hn : FiniteOrder (R := R) (-U) := by simpa using g.scale (-1)
  apply (h.add hn).detect
  rw [LinearMap.add_comp,LinearMap.neg_comp,e,add_neg_cancel]

theorem TraceDistribution.unique (h : TraceDistribution (R := R) X A)
    (g : TraceDistribution (R := R) Y A) (a : Admitted R A) :
    X.trace A = Y.trace A := by
  apply h.bounded.ext g.bounded
  exact (h.restrict_eq a).trans (g.restrict_eq a).symm

theorem TraceDistribution.match_of_dense (h : TraceDistribution (R := R) X A)
    (g : TraceDistribution (R := R) Y B) (a : Admitted R A) (b : Admitted R B)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)
    (hi : Function.Injective f) (hd : DenseRange f) : X.trace A = Y.trace B := by
  apply h.bounded.ext g.bounded
  exact (h.restrict_eq a).trans ((trace_match a b f e hi hd).trans (g.restrict_eq b).symm)

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
