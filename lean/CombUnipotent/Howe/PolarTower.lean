import CombUnipotent.Howe.PolarIteration

/-!
# A nonvanishing range for both towers

The integral representation is irreducible. The map from the full
representation is a surjection onto it. Simplicity of the full object
is equivalent to agreement with the integral label in this range.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate


variable (P R : Choices) {xs : DualPart} {x : ℕ} (p : Paint xs)

theorem aligned_integral_nonzero (h : Aligned P p) : Nontrivial (integralRep p).V :=
  (aligned_polar P p h).nontrivial (rowPhase_ne P p)

theorem aligned_integral_simple (h : Aligned P p) : (integralRep p).Simple :=
  (integral_iterates p).simple_iff.mpr (aligned_integral_nonzero P p h)

theorem aligned_full_nonzero (h : Aligned P p) : Nontrivial (row_rep R p).V := by
  have : Nontrivial (repAt p (integralRow p)).V := aligned_integral_nonzero P p h
  obtain ⟨f,_,hf,_⟩ := (integral_iterates p).quotient R
  exact hf.nontrivial

theorem aligned_quotient (h : Aligned P p) :
    (row_rep R p).Quotient (integralRep p) ∧ (integralRep p).Simple ∧
    Unitarizable (integralRep p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (integralRep p)) ∧
    HasOrder (cover p.kind p.sign) (integralRep p) (order p) := by
  have t := integral_iterates p
  exact ⟨t.quotient R,aligned_integral_simple P p h,t.unitary,t.genuine,t.bound⟩

theorem aligned_full_simple_iff (h : Aligned P p) :
    (row_rep R p).Simple ↔ row R p = integralRow p :=
  (integral_iterates p).simple_full R (aligned_integral_nonzero P p h)

variable (q : Paint (x :: xs)) {Q : SchrödingerPair (TargetGroup q) (SourceGroup q)}
  {X : Theory.Action (SourceGroup q).G} {m : Measure (SourceGroup q).G} [m.IsHaarMeasure]
  (D : StepData q Q X m) (r : integralRow q.tail = tag q.kind.dual q.tail.sign (label X))

include r in
theorem aligned_step_coefficient (h : Aligned P q) :
    HasPolar Q.target (afterIntegral q D) (rowPhase P q) := by
  rw [Aligned] at h
  exact polar_step P q D r (aligned_polar P q.tail h.1) h.2

include r in
theorem aligned_integral_test (h : Aligned P q) :
    ∃ x u y v, (∫ k, D.J (inputAction q X k x) y * Q.ω.coeff (1,k) u v ∂m) ≠ 0 :=
  (integral_simple_test q D r).mp (aligned_integral_simple P q h)

end BMSZ.Howe.SmoothTower
