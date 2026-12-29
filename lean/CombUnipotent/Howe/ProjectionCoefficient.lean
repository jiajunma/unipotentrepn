import CombUnipotent.Howe.ProjectionWeight

/-!
# The coefficient test before the output twist

The signed support test implies a nonzero matrix integral. A single
nonzero coefficient suffices to determine the simple head but does
not by itself determine its top cycle.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult
variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem step_head_test (s : (row_rep P p.tail).Simple)
    (u : Unitarizable (row_rep P p.tail))
    (a : HasOrder (cover p.tail.kind p.tail.sign) (row_rep P p.tail) (order p.tail)) :
    (∃ x t y v, (∫ g, D.J (inputAction p (prior P p) g x) y * Q.ω.coeff (1,g) t v ∂m) ≠ 0) ↔
      Unitarizable D.left ∧ D.left.Simple ∧
      ∀ N : Invariant (full Q.ω (inputAction p (prior P p))),
        MaximalIn (whole (full Q.ω (inputAction p (prior P p)))) N ↔
        N.val = D.projection.ker := by
  obtain ⟨_,_,ho,hs⟩ := prior_bounds P p D ((prior_order P p).mpr a)
  exact theta_positive_head_test D ((simple_twist (pre p)).mpr ((prior_simple P p).mpr s))
    (unitary_twist (pre p) ((prior_unitary P p).mpr u)) hs ho

theorem point_nonzero (h : Meets p (operators (afterIntegral p D))) :
    ∃ x t y v, (∫ g, D.J (inputAction p (prior P p) g x) y * Q.ω.coeff (1,g) t v ∂m) ≠ 0 := by
  have n := Associated.nonzero ((point_criterion P p D).mp h).2 (Homogeneous.paint_ne p)
  exact D.nonzero_iff.mp n

theorem point_head (s : (row_rep P p.tail).Simple) (u : Unitarizable (row_rep P p.tail))
    (a : HasOrder (cover p.tail.kind p.tail.sign) (row_rep P p.tail) (order p.tail))
    (h : Meets p (operators (afterIntegral p D))) :
    (afterIntegral p D).Simple ∧ Unitarizable (afterIntegral p D) ∧
    ∀ N : Invariant (operators (row_rep P p)),
      MaximalIn (whole (operators (row_rep P p))) N ↔ N.val = (project P p D).ker := by
  obtain ⟨b,t,_⟩ := (step_head_test P p D s u a).mp (point_nonzero P p D h)
  have i := unitary_twist (post p) b
  obtain ⟨r,k⟩ := project_head P p D s i t.1
  exact ⟨r,i,k⟩

end BMSZ.Theory.Paper.Howe
