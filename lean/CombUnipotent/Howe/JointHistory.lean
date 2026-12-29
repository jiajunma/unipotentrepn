import CombUnipotent.Howe.JointFrame
import CombUnipotent.Howe.WeylCatalog

/-!
# The joint highest coefficients on all registered histories

The matrix convention is prescribed once per single group, before
choosing a partition or a lift. The history supplies the two vacuum
lines and the rank comparison on each actual pair.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open BMSZ.Theory.Paper.Howe BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (hAtlas : OscillatorChoice.SmoothAtlas b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

def NormalizedModels : Prop :=
  ∀ s z hz, NormalizedChart (t s z hz).harishChandra

theorem models_normalized : NormalizedModels b t := fun s z v ↦ (t s z v).normalized

variable {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}

theorem painted_chart [LocalAssumptions (core D)] {ys : DualPart} (p : Paint ys) :
    NormalizedChart ((lie b t).hc p) :=
  models_normalized b t _ _ (parameter p).valid

theorem history_tests [LocalAssumptions (core D)] (F : Choices (forms b).stages)
    (r : RowFrame T) (hr : r ∈ (scope b hAtlas t h F).fullLifts T) :
    ∃ (v : ModelAt S) (v' : ModelAt A)
      (H : v.HarishChandra S.center) (H' : v'.HarishChandra A.center),
      BMSZ.Howe.CenterTransfer.Tests H H' r.w r.w' := by
  have e := history_lines b hAtlas t h F r hr
  change TransferAt b hAtlas t h F r at hr
  cases hr with
  | atRow i _ =>
    exact ⟨_,_,_,_,frame_tests _ _ _ e (painted_chart b t i.p)
      (painted_chart b t i.p.tail)⟩

variable (c : CycleDataAt b hAtlas t h)

theorem combined_tests (r : RowFrame T)
    (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T) :
    ∃ (v : ModelAt S) (v' : ModelAt A)
      (H : v.HarishChandra S.center) (H' : v'.HarishChandra A.center),
      BMSZ.Howe.CenterTransfer.Tests H H' r.w r.w' := by
  obtain ⟨a,e⟩ := hr
  let := a
  exact history_tests b hAtlas t h (actualChoices b) r e

theorem transfer_of_normalized_indices
    (hc : ∀ s z hz, Set.range (b s z hz).center.incl =
      (realInvariants (t s z hz).realization : Set (b s z hz).R)) :
    Transfers (combinedList b hAtlas t h c) :=
  transfer_of_indices_and_tests b hAtlas t h c hc (fun r hr ↦ combined_tests b hAtlas t h c r hr)

end BMSZ.Theory.GoodIntegral.Actual
