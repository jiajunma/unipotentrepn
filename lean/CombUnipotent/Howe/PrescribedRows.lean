import CombUnipotent.Howe.PrescribedDoubling
import CombUnipotent.Howe.SobolevRows

/-!
# A prescribed Hilbert source at any row

The right action of an integral step is the actual smooth dual in
the matrix integral. The growth estimate survives passage to any
completion with the exact translation cost. In particular no
unitarity premise is needed to place that pair.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open RallisRange.SourceNorms Prescribed

/-- The coefficient in every admissible Hilbert completion, with both
compact topologies and the specified order. -/
def InEveryCompletion (A : ClassicalGroup) (X Y : Action A.G) (J : Pairing X.V Y.V)
    (μ : ℝ) : Prop :=
  letI : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : X.V →L[ℂ] H), Function.Injective j → DenseRange j → ExactCost (operators X) (normA j) →
    ∃ v : Y.V →L⋆[ℂ] H, Function.Injective v ∧ DenseRange v ∧ realized j v = J ∧
      (∀ u : Y.V →L⋆[ℂ] H, realized j u = J → u = v) ∧
      SmoothTopology (⇑(operators X) ∘ A.native.K.subtype) {t | Direction t} (normA j) ∧
      SmoothTopology (⇑(operators Y) ∘ A.native.K.subtype) {t | Direction t} (normD v) ∧
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) (realized j v)

variable {A : ClassicalGroup} {d : A.CoverData} {X Y : Action A.G} {μ : ℝ}
  {J : Pairing X.V Y.V}

theorem in_every_completion (b : Contragredient d (operators X) (operators Y) J)
    (h : HasOrder d X μ) : InEveryCompletion A X Y J μ := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  intro H n i c j hi hd hc
  obtain ⟨_,_,a,ha⟩ := h
  have ht := topologies b hi hd hc
  refine ⟨Prescribed.dual b hi hd hc,Prescribed.injective b hi hd hc,
    Prescribed.dense b hi hd hc,realized_eq b hi hd hc,?_,ht.1,ht.2,
    (realized_bounded b hi hd hc μ).mpr ((a.order_iff b μ).mp ha)⟩
  intro u hu
  apply (dual_eq b hi hd hc ?_).symm
  intro x y
  exact congrArg (fun L : Pairing X.V Y.V ↦ L x y) hu.symm

theorem HasOrder.completions (h : HasOrder d X μ) :
    ∃ (Y : Action A.G) (J : Pairing X.V Y.V), Contragredient d (operators X) (operators Y) J ∧
      InEveryCompletion A X Y J μ := by
  obtain ⟨Y,J,b,hb⟩ := h
  exact ⟨Y,J,b,in_every_completion b ⟨Y,J,b,hb⟩⟩

namespace IntegralModel

variable {S : ClassicalGroup} {Q : SchrödingerPair S A}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

theorem prescribed_output (r : GrowthStep S.sig A.sig μ) (h : HasOrder Q.source X μ) :
    InEveryCompletion S D.left D.right (Pairing.reduce D.matrix.form)
      ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim) :=
  in_every_completion D.pairing (D.hasOrder r h)

end IntegralModel

section Step
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]

theorem prescribed_step (D : StepData p Q X m) (h : HasOrder Q.source X (order p.tail)) :
    InEveryCompletion (TargetGroup p) (afterIntegral p D) (rightStep p D)
      (Pairing.reduce D.matrix.form) (order p) :=
  in_every_completion (step_dual p D) (step_order p D h)

theorem prescribed_integral_step (D : StepData p Q (integralPrior p) m) :
    InEveryCompletion (TargetGroup p) (afterIntegral p D) (rightStep p D)
      (Pairing.reduce D.matrix.form) (order p) :=
  prescribed_step p D (integral_prior_bound p)

end Step

variable {xs : DualPart} {x : ℕ} (P : Choices)

theorem prescribed_integral (p : Paint xs) :
    ∃ (Y : Action (groupAt p.kind p.sign).G) (J : Pairing (integralRep p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (integralRep p)) (operators Y) J ∧
      InEveryCompletion (groupAt p.kind p.sign) (integralRep p) Y J (order p) :=
  (integral_iterates p).bound.completions

theorem prescribed_row (p : Paint xs) (h : Passes p) :
    ∃ (Y : Action (groupAt p.kind p.sign).G) (J : Pairing (row_rep P p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (row_rep P p)) (operators Y) J ∧
      InEveryCompletion (groupAt p.kind p.sign) (row_rep P p) Y J (order p) := by
  obtain ⟨_,_,_,b⟩ := passes_analytic P p h
  exact b.completions

theorem prescribed_one_row (p : Paint [x]) :
    ∃ (Y : Action (TargetGroup p).G) (J : Pairing (row_rep P p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (row_rep P p)) (operators Y) J ∧
      InEveryCompletion (TargetGroup p) (row_rep P p) Y J (rowOrder p) := by
  obtain ⟨_,_,_,b⟩ := one_row P p
  exact b.completions

end BMSZ.Howe.SmoothTower
