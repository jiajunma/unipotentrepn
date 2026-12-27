import CombUnipotent.Analysis.IntegralTenMetricTensor

/-! # Changing the dual realization in the Haar integral -/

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

def UniqueMetric (X : Smooth A) : Prop :=
  ∀ b c : Witness X, ∃ z : ℂ, z ≠ 0 ∧
    ∀ x y, c.pair y (c.conjugation x) = z * b.pair y (b.conjugation x)

namespace Theta
open Heisenberg.TensorIdentification
variable {T : Theta S X x} {b c : Witness X} (I : T.Integral b) (J : T.Integral c)

theorem Integral.ker_eq (h : UniqueMetric X) : I.matrix.form.ker = J.matrix.form.ker := by
  obtain ⟨z,hz,he⟩ := h b c
  have h₁ := CompletedTensor.conjMap_dense b.conjugation
    (conjugation (l := T.l)) b.dense conjugation_dense
  have h₂ := CompletedTensor.conjMap_dense c.conjugation
    (conjugation (l := T.l)) c.dense conjugation_dense
  rw [← realize_flip_ker I.matrix.continuous_form h₁,← realize_flip_ker J.matrix.continuous_form h₂]
  apply Metric.kernels z hz
  apply Metric.extend z (realize_continuous I.matrix.continuous_form _)
    (realize_continuous J.matrix.continuous_form _)
  intro x y u v
  simp only [realize_apply,CompletedTensor.conjMap_pure,I.matrix.formula,J.matrix.formula]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g ↦ ?_
  change c.pair (T.input g u) (c.conjugation x) * _ =
    z * (b.pair (T.input g u) (b.conjugation x) * _)
  rw [he,mul_assoc]

theorem Integral.change_pair {v : MarkedCycle} (h : UniqueMetric X) :
    S.cycles.has ((Symplectic.target T.Ω).onQuotient I.matrix) v →
    S.cycles.has ((Symplectic.target T.Ω).onQuotient J.matrix) v :=
  same_action (I.ker_eq J h) (π := fun g ↦ (Symplectic.target T.Ω).onTensor X.E g)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def Ambient.change (h : UniqueMetric X) {P : Program S A} (r : T.Twists P)
    (a : T.Ambient P b) (L : T.Integral c) : T.Matching c L :=
  Reads.matching (T := T) (Λ := L) (P := P) (f := a.first)
    ⟨r.input,r.output,a.full,a.matrix.change_pair L h a.integral⟩
    (a.comparison.equalities P.setup P.member)

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
