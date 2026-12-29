import CombUnipotent.Howe.CompactRecoverIntegral

/-!
# Analytic assertions of Theorem 10.9 at all compact steps

The compact source and compact target criteria impose no
restrictions on the other suffixes.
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

variable {x : ℕ} {xs : DualPart} (P : Choices)

theorem compact_target_all (p : Paint xs) [CompactSpace (groupAt p.kind p.sign).G] :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧ row P p = integralRow p := by
  have t := passes_compact_target p
  obtain ⟨a,b,c,d⟩ := passes_analytic P p t
  exact ⟨a,b,c,d,(passes_full P p t).2⟩

variable (p : Paint (x :: xs)) [CompactSpace (SourceGroup p).G]

theorem compact_source_all :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧ row P p = integralRow p := by
  have t := passes_compact_all p
  obtain ⟨a,b,c,d⟩ := passes_analytic P p t
  exact ⟨a,b,c,d,(passes_full P p t).2⟩

variable (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem compact_step_match :
    Nonempty (Action.Match (row_rep P p) (afterIntegral p D)) ∧
    (afterIntegral p D).Simple ∧
    Unitarizable (afterIntegral p D) ∧
    Genuine (TargetGroup p).native.defining (operators (afterIntegral p D)) ∧
    HasOrder (cover p.kind p.sign) (afterIntegral p D) (order p) := by
  have := (tail_smooth P p).poly
  have hi := D.injective_iff.mpr (SchrödingerPair.compact_kernel D.matrix D.paired)
  let i := rowIdentification P p D (tail_smooth P p) (tail_label P p) hi
  obtain ⟨a,b,c,d,_⟩ := compact_source_all P p
  exact ⟨⟨i⟩,TypeAPacket.matched_simple i a,(unitary_match i).mp b,
    genuine_match i c,HasOrder.pull (TypeAPacket.inverse i) d⟩

theorem compact_step_data :
    ∃ D : StepData p Q (prior P p) m, 0 < D.c ∧ D.InputBound (order p.tail) ∧
      Overconvergent (TargetGroup p) (SourceGroup p) (inputAction p (prior P p)) D.J ∧
      Nonempty (Action.Match (row_rep P p) (afterIntegral p D)) ∧
      (afterIntegral p D).Simple := by
  have h := (passes_analytic P p.tail (compact_tail_passes p)).2.2.2
  obtain ⟨D,hc,hb,ho⟩ := row_exists P p Q m h
  have hd := compact_step_match P p Q m D
  exact ⟨D,hc,hb,ho,hd.1,hd.2.1⟩

end BMSZ.Howe.SmoothTower
