import CombUnipotent.Howe.CompactJetMetrics

/-!
# The Hilbert smooth vectors in both theta towers

Every iterated integral quotient has the asserted unitary completion,
including a zero quotient. The assertions for a full lift with a
given form hold at any depth. Existence of that form on a longer
full tower follows from the explicit suffix tests.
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

variable {xs : DualPart} {x : ℕ} (P : Choices)

theorem Iterates.completion {p : Paint xs} {i : Index} (t : Iterates p i) :
    ∃ (K : Form (repAt p i).V) (u : UnitaryForm (fun g ↦ operators (repAt p i) g) K),
      Recovers (cover p.kind p.sign) (repAt p i) u :=
  completion_of_unitary t.smooth t.unitary

theorem integral_vectors (p : Paint xs) :
    ∃ (K : Form (integralRep p).V) (u : UnitaryForm (fun g ↦ operators (integralRep p) g) K),
      Recovers (cover p.kind p.sign) (integralRep p) u :=
  (integral_iterates p).completion

theorem row_vectors (p : Paint xs) {K : Form (row_rep P p).V}
    (u : UnitaryForm (fun g ↦ operators (row_rep P p) g) K) :
    Recovers (cover p.kind p.sign) (row_rep P p) u :=
  recovers u (row_smooth P p)

theorem row_completion_of_tests (p : Paint xs) (h : Passes p) :
    ∃ (K : Form (row_rep P p).V) (u : UnitaryForm (fun g ↦ operators (row_rep P p) g) K),
      Recovers (cover p.kind p.sign) (row_rep P p) u :=
  completion_of_unitary (X := row_rep P p) (row_smooth P p) (passes_analytic P p h).2.1

theorem one_row_completion (p : Paint [x]) :
    ∃ (K : Form (row_rep P p).V) (u : UnitaryForm (fun g ↦ operators (row_rep P p) g) K),
      Recovers (cover p.kind p.sign) (row_rep P p) u :=
  completion_of_unitary (X := row_rep P p) (row_smooth P p) (one_row P p).2.1

end BMSZ.Howe.SmoothTower
