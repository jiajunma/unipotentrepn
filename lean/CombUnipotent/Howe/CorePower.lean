import CombUnipotent.Howe.CoreIntrinsic
import CombUnipotent.Howe.CoreMaximal
import CombUnipotent.Annihilator.ActualProjection

/-! # The bound for the greatest stable ideal forces a power into any small quotient -/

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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

open MixedBound

variable {ys : DualPart} (p : Paint ys) (a : DefiningBasis (groupAt p.kind p.sign))
  (lo : traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)))
  {J : TwoSidedIdeal (matrixEnvelope p)}
  (hc : definingKernel p a ⊆ J)
  (hu : AV.DualSpace.dim (rowVariety p J) ≤ traceDimension p (stratum p))

include lo hc hu

theorem prime_is_maximal (I : TwoSidedIdeal (matrixEnvelope p)) (e : J ≤ I)
    (hp : MixedBound.Prime I) : IsCoatom I := by
  refine ⟨hp.1,fun L h ↦ ?_⟩
  by_contra hn
  have hl := (rowIdeal_lower p a).mpr lo L hn (fun x hx ↦ h.le (e (hc hx)))
  let P := AV.enveloping (matrixLie (groupAt p.kind p.sign).space)
  have hle : AV.DualSpace.dim (P.variety I) ≤ AV.DualSpace.dim (P.variety L) :=
    (AV.DualSpace.dim_mono (P.antitone e)).trans (hu.trans hl)
  rw [P.dim_variety,P.dim_variety] at hle
  exact (P.dimension_lt hp h hn).not_ge hle

theorem rowIdeal_power : ∃ n, Power (rowIdeal p) n J := by
  have : IsNoetherianRing (matrixEnvelope p) :=
    noetherian (AV.enveloping (matrixLie (groupAt p.kind p.sign).space)).filt
  apply power_of_primes
  intro I e hp
  exact AC.Isometry.greatest_le_maximal (a.columnKernel_stable _) (rowIdeal_spec p a)
    (prime_is_maximal p a lo hc hu I e hp) (fun _ hx ↦ e (hc hx))

end BMSZ.Theory.Paper.Howe
