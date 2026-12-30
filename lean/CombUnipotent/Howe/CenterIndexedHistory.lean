import CombUnipotent.Howe.CenterChartCatalog

/-!
# The same center indices on the native row and every open quotient

Choose the change of algebra once per signature. Its index values
are those of the original catalog, independently of the history,
the chosen smooth models and the quotient.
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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open GoodCoinvariant GoodParameter

variable {D : LocalData} {M : Models} (b : Catalog D M) (t : LieModels b)

def catalogChart (s z h) : (b s z h).R ≃ₐ[ℂ] algebraAt (cover s z) :=
  (compare_native h (t s z h).toAtGroup (t s z h).normalized).choose

def catalogCenter (s z h) : centerAt (cover s z) (b s z h).Z :=
  nativeIndex (b s z h) h (catalogChart b t s z h)

theorem catalog_standard (s z h) :
    ∃ c : (nativeModel (cover s z)).HarishChandra (catalogCenter b t s z h), StandardCenter c :=
  (compare_native h (t s z h).toAtGroup (t s z h).normalized).choose_spec

variable {ys : DualPart} (p : Paint ys) (P : Choices)

abbrev paintedFormAt := b p.kind p.sign (parameter p).valid

abbrev paintedCenter : centerAt (atCover p) (paintedFormAt b p).Z :=
  catalogCenter b t p.kind p.sign (parameter p).valid

theorem catalog_history :
    ∃ c : (nativeModel (atCover p)).HarishChandra (paintedCenter b t p),
      StandardCenter c ∧ AlongCenters p c := by
  obtain ⟨c,a⟩ := catalog_standard b t p.kind p.sign (parameter p).valid
  exact ⟨c,a,standard_history (standard_from_catalog b t) p a⟩

theorem catalog_character :
    Infinitesimal (rowDiff P p)
      (catalogChart b t p.kind p.sign (parameter p).valid ∘ (paintedFormAt b p).center.incl)
      ((paintedFormAt b p).center.character ys) := by
  obtain ⟨c,_,h⟩ := catalog_history b t p
  exact history_character p P c h

theorem catalog_quotient_character {Y : Action (groupAt p.kind p.sign).G}
    (q : (row_rep P p).Quotient Y) :
    Infinitesimal (actionDiff (atCover p) (quotient_smooth p P q))
      (paintedCenter b t p).incl ((paintedFormAt b p).center.character ys) := by
  obtain ⟨c,_,h⟩ := catalog_history b t p
  exact quotient_character p P q c h

theorem catalog_iterated_character {i : Index} (g : Iterates p i) :
    Infinitesimal (actionDiff (atCover p) g.smooth)
      (paintedCenter b t p).incl ((paintedFormAt b p).center.character ys) := by
  obtain ⟨c,_,h⟩ := catalog_history b t p
  exact iterated_character p c h g

end BMSZ.Theory.Paper.Howe
