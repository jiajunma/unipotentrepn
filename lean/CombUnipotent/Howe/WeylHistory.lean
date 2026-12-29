import CombUnipotent.Howe.History
import CombUnipotent.Howe.WeylFrame
import CombUnipotent.Howe.CenterRegistry

/-!
# The two invariant images on every registered history

Recover the two fixed vacuum lines from the original doubled
family. In particular the assertion concerns the two actions already
present in the registered frame, also on rows of even orthogonal
quaternionic type and on zero-dimensional sources.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open BMSZ.Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (hAtlas : OscillatorChoice.SmoothAtlas b) [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

variable {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}

theorem history_lines (r : RowFrame T) (hr : r ∈ (scope b hAtlas t h F).fullLifts T) :
    ∃ (m : S.toClassicalGroup.CoverData) (n : A.toClassicalGroup.CoverData),
      Two.Normalized T.Ω m.standard.line n.standard.line := by
  change TransferAt b hAtlas t h F r at hr
  cases hr with
  | atRow i _ =>
    let m := row b hAtlas t h F i
    exact placed_lines m.Z.family _ m.same

theorem history_intersection (r : RowFrame T) (hr : r ∈ (scope b hAtlas t h F).fullLifts T)
    (v : ModelAt S) (v' : ModelAt A) :
    (realInvariants v).map r.w = r.w.range ⊓ r.w'.range ∧
    (realInvariants v').map r.w' = r.w.range ⊓ r.w'.range :=
  frame_images r v v' (history_lines b hAtlas t h F r hr)

theorem history_lifts (r : RowFrame T) (hr : r ∈ (scope b hAtlas t h F).fullLifts T)
    (v : ModelAt S) (v' : ModelAt A)
    (hc : Set.range S.center.incl = (realInvariants v : Set S.R))
    (hc' : Set.range A.center.incl = (realInvariants v' : Set A.R)) :
    Lifts S.center A.center r.w r.w' ∧ Lifts A.center S.center r.w' r.w :=
  frame_lifts r v v' (history_lines b hAtlas t h F r hr) hc hc'

end BMSZ.Theory.GoodIntegral.Actual
