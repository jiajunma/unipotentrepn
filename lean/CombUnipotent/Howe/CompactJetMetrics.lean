import CombUnipotent.Howe.CompactJetStage
import CombUnipotent.Howe.SobolevRows

/-!
# The Hilbert spaces obtained by the actual matrix integrals

The invariant form of the lift uses the specified form on its
source and the specified Haar measure. Use this same form for the
strong orbit derivatives, also after twisting at a row.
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
open CompactJet Analysis.Polar.Lie

variable {A : ClassicalGroup} {d : A.CoverData} {X : Action A.G}
  {F : Form X.V} (u : UnitaryForm (fun g ↦ operators X g) F)

def Recovers (d : A.CoverData) (X : Action A.G) {F : Form X.V}
    (u : UnitaryForm (fun g ↦ operators X g) F) : Prop :=
  ∃ hc : ∀ x, Continuous fun g ↦ operators X g x,
    ∀ (B : CartanAxes A.space A.sig) (y : u.space.H),
      (StrongVector (u.bridge hc).act (axes d B) y ↔ y ∈ Set.range u.space.embed) ∧
      (StrongVector (u.bridge hc).act (allLines (S := A)) y ↔ y ∈ Set.range u.space.embed)

theorem recovers (a : CasselmanWallach d (operators X)) : Recovers d X u := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  exact ⟨a.strong,fun B y ↦ ⟨vector_iff B a u.space u y,all_iff a u.space u y⟩⟩

theorem completion_of_unitary (a : CasselmanWallach d (operators X)) (v : Unitarizable X) :
    ∃ (K : Form X.V) (b : UnitaryForm (fun g ↦ operators X g) K), Recovers d X b := by
  obtain ⟨K,b⟩ := (form_iff X).mp v
  exact ⟨K,b,recovers b a⟩

namespace IntegralModel

variable {S : ClassicalGroup} {Q : SchrödingerPair S A}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
  {μ : ℝ} (r : GrowthStep S.sig A.sig μ) (h : HasOrder Q.source X μ)

theorem metric_vectors :
    Recovers Q.target D.left (D.metric_unitary r h u) :=
  recovers _ D.smooth

end IntegralModel

section Step
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {Y : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]
  (D : StepData p Q Y m) {H : Form Y.V} (v : UnitaryForm (fun g ↦ operators Y g) H)
  (h : HasOrder Q.source Y (order p.tail))

theorem stepMetric_vectors :
    Recovers Q.target (afterIntegral p D) (stepMetric_unitary p D v h) :=
  recovers _ (step_smooth p D)

end Step

end BMSZ.Howe.SmoothTower
