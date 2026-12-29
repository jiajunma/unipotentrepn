import CombUnipotent.Howe.CompactTowerAll
import CombUnipotent.Howe.CompactJetRows
import CombUnipotent.Howe.PrescribedRows

/-!
# Smooth vectors of the full and integral lifts at compact steps

The first realization uses a unitary form on the full row.
The second uses the metric induced by the prescribed integral.
The coefficient estimate holds in every exact-cost completion.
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

variable {x : ℕ} {xs : DualPart} (P : Choices) (p : Paint (x :: xs))
  [CompactSpace (SourceGroup p).G]

theorem compact_row_completions :
    (∃ (K : Form (row_rep P p).V) (u : UnitaryForm (fun g ↦ operators (row_rep P p) g) K),
      Recovers (cover p.kind p.sign) (row_rep P p) u) ∧
    ∃ (Y : Theory.Action (TargetGroup p).G) (J : Pairing (row_rep P p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (row_rep P p)) (operators Y) J ∧
      InEveryCompletion (TargetGroup p) (row_rep P p) Y J (order p) :=
  ⟨row_completion_of_tests P p (passes_compact_all p),prescribed_row P p (passes_compact_all p)⟩

theorem compact_step_completions :
    ∃ (K : Form (prior P p).V) (u : UnitaryForm (fun g ↦ operators (prior P p) g) K)
      (h : HasOrder (cover p.kind.dual p.tail.sign) (prior P p) (order p.tail)),
      ∀ (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
        (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] (D : StepData p Q (prior P p) m),
        Recovers Q.target (afterIntegral p D) (stepMetric_unitary p D u h) ∧
        InEveryCompletion (TargetGroup p) (afterIntegral p D) (rightStep p D)
          (Pairing.reduce D.matrix.form) (order p) := by
  have a := passes_analytic P p.tail (compact_tail_passes p)
  obtain ⟨K,u⟩ := (form_iff _).mp ((prior_unitary P p).mpr a.2.1)
  have h := (prior_order P p).mpr a.2.2.2
  exact ⟨K,u,h,fun _ _ _ D ↦ ⟨stepMetric_vectors p D u h,prescribed_step p D h⟩⟩

end BMSZ.Howe.SmoothTower
