import CombUnipotent.Howe.ProjectionHead

/-!
# Pullback of the actual form and reduced pairing on the same projection

The quotient map specifies both transports. Its injectivity is used
for positive definiteness and separation. The estimate itself uses
only continuity and equivariance.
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

variable {S : ClassicalGroup} {d : S.CoverData} {X Y W : Action S.G}

theorem same_form {f : X.V →L[ℂ] Y.V} (e : X.Intertwines Y f)
    (h : Function.Injective f) (u : Unitarizable Y) :
    ∃ B : Positive.Form Y.V, Positive.UnitaryForm (fun g ↦ operators Y g) B ∧
      Positive.UnitaryForm (fun g ↦ operators X g) (transported f B) := by
  obtain ⟨B,hB⟩ := (form_iff Y).mp u
  exact ⟨B,hB,pull_unitary hB h e⟩

theorem same_bound (m : Action.Match X Y) {J : Pairing Y.V W.V}
    (b : Contragredient d (operators Y) (operators W) J) {μ : ℝ}
    (g : Bounded S.native.geometry S.sig.kind.mult μ S.native.profile (operators Y) J) :
    Contragredient d (operators X) (operators W) (J.comp m.f.toLinearMap) ∧
    Bounded S.native.geometry S.sig.kind.mult μ S.native.profile (operators X)
      (J.comp m.f.toLinearMap) :=
  ⟨⟨b.left.transport (equivalence (TypeAPacket.inverse m)) (intertwines _),b.right,
    pull_paired b.pairing m.top.injective m.onto m.intertwines⟩,pull_bound g m.intertwines⟩

variable {A : ClassicalGroup} {Q : SchrödingerPair S A} {U : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q U m)

open ActualMargins

theorem integral_bound {μ : ℝ} (hμ : 0 < first S.sig A.sig μ) (hb : D.InputBound μ)
    (hi : Function.Injective D.projection) :
    let L : Pairing D.left.V D.right.V := Pairing.reduce D.matrix.form
    let J := L.comp D.projection.toLinearMap
    Contragredient Q.target (full Q.ω (operators U)) (operators D.right) J ∧
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      (full Q.ω (operators U)) J := by
  have := D.paired.left.poly
  let q := D.identification (D.injective_iff.mp hi)
  exact same_bound (W := D.right) q D.pairing
    (Q.proposition_6_12_intrinsic D.matrix D.paired hμ hb).2.2

end BMSZ.Theory.Paper.Howe
