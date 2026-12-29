import CombUnipotent.Howe.StepModel

/-!
# The uncorrected row exponent from the corrected integral estimate

At the last step compactness permits an arbitrary change of input
exponent. With at least two rows the preceding exponent already
has sufficient margin, including at equality of the row lengths.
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

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
variable {μ : ℝ} (a : GrowthStep S.sig A.sig μ)

def InputBound (μ : ℝ) : Prop :=
  Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) D.J

include a

theorem over (h : D.InputBound μ) : Overconvergent S A (operators X) D.J :=
  ⟨μ,a.margins.2.2.2.1,h⟩

theorem margin : 0 < ActualMargins.first S.sig A.sig μ := by
  have h := a.margins.2.2.2.1
  have he : 0 ≤ A.sig.kind.extra := by cases A.sig.kind <;> norm_num [Kind.extra]
  unfold ActualMargins.first
  linarith

theorem reduced_bound (h : D.InputBound μ) :
    Bounded S.native.geometry S.sig.kind.mult ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim)
      S.native.profile ((Symplectic.target Q.ω).onQuotient D.matrix) (Pairing.reduce D.matrix.form) := by
  rcases a.margins.2.1 with hr|hd
  · have := A.compact_iff_rank.mpr hr
    exact Q.compact_decay D.matrix D.paired
  have he : A.sig.kind.delta = S.sig.kind.delta := by
    rw [a.margins.1,Kind.delta,Kind.delta,Kind.dual_mult]
  have hm : S.sig.kind.delta ≤ ActualMargins.first S.sig A.sig μ := he ▸ hd
  have hb := (Q.proposition_6_12_intrinsic D.matrix D.paired (margin a) h).2.2
  rwa [corrected,loss_zero hm,sub_zero] at hb

theorem exists_bound (Q : SchrödingerPair S A) (m : Measure A.G) [m.IsHaarMeasure]
    (h : HasOrder Q.source X μ) :
    ∃ D : IntegralModel Q X m, 0 < D.c ∧ D.InputBound μ := by
  obtain ⟨Y,J,b,hb⟩ := h
  have ho : Overconvergent S A (operators X) J := ⟨μ,a.margins.2.2.2.1,hb⟩
  obtain ⟨_,_,_,r,s,c,L,hc,_⟩ := Q.convergent_quotient b m ho.ordinary
  exact ⟨⟨Y,J,b,r,s,c,L⟩,hc,hb⟩

end IntegralModel

end BMSZ.Howe.SmoothTower
