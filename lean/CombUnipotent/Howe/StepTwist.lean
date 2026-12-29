import CombUnipotent.Howe.StepIdentity

/-!
# The two prescribed characters in an integral step

The action before taking the integral uses the character selected
by the deletion. The output uses the second character, on the
target. Neither operation changes the underlying quotient map.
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

section
variable {G : Type} [Group G] [TopologicalSpace G] (χ : UnitaryCharacter G)
  {X Y : Action G}

theorem simple_twist : (GoodTower.twist χ.val X).Simple ↔ X.Simple := by
  constructor
  · intro s
    refine ⟨s.1,fun W hc hw ↦ s.2 W hc ?_⟩
    exact fun g x hx ↦ W.smul_mem _ (hw g x hx)
  intro s
  refine ⟨s.1,fun W hc hw ↦ s.2 W hc ?_⟩
  let m : Invariant (χ.twist (operators X)) := ⟨W,hc,hw⟩
  exact ((untwist χ) m).prop.2

theorem unitary_twist (u : Unitarizable X) : Unitarizable (GoodTower.twist χ.val X) :=
  GLUnitary.twist_unitary _ (fun g ↦ by rw [Complex.normSq_eq_norm_sq,χ.unit,one_pow]) u

theorem quotient_twist (q : X.Quotient Y) :
    (GoodTower.twist χ.val X).Quotient (GoodTower.twist χ.val Y) := by
  obtain ⟨f,e,h,o⟩ := q
  exact ⟨f,fun g x ↦ (map_smul f (χ.val g) (X.act g x)).trans
    (congrArg (χ.val g • ·) (e g x)),h,o⟩

end

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]

abbrev beforeAction (X : Action (SourceGroup p).G) := GoodTower.twist (pre p).val X

abbrev StepData (X : Action (SourceGroup p).G) (m : Measure (SourceGroup p).G)
    [m.IsHaarMeasure] := IntegralModel Q (beforeAction p X) m

def afterIntegral {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    (D : StepData p Q X m) := GoodTower.twist (post p).val D.left

theorem step_exists (m : Measure (SourceGroup p).G) [m.IsHaarMeasure]
    (h : HasOrder Q.source X (order p.tail)) :
    ∃ D : StepData p Q X m, 0 < D.c ∧ D.InputBound (order p.tail) :=
  IntegralModel.exists_bound (step_range p) Q m (h.twist (pre p))

end BMSZ.Howe.SmoothTower
