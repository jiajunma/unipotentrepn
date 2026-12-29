import CombUnipotent.Howe.WeylHistory

/-!
# Central lifts for the actual integral catalog

The full-operator intersection requires no identification of
central parameters. For the indexed version, make the comparison
of the single-group centers explicit. Only the joint highest weight
test remains after that comparison.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open BMSZ.Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (hAtlas : OscillatorChoice.SmoothAtlas b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

variable (c : CycleDataAt b hAtlas t h)
variable {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}

theorem combined_intersection (r : RowFrame T)
    (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T) (v : ModelAt S) (v' : ModelAt A) :
    (realInvariants v).map r.w = r.w.range ⊓ r.w'.range ∧
    (realInvariants v').map r.w' = r.w.range ⊓ r.w'.range := by
  obtain ⟨a,e⟩ := hr
  let := a
  exact history_intersection b hAtlas t h (actualChoices b) r e v v'

variable (hc : ∀ s z hz, Set.range (b s z hz).center.incl =
  (realInvariants (t s z hz).realization : Set (b s z hz).R))

include hc

theorem painted_indices [LocalAssumptions (core D)] {ys : DualPart} (p : Paint ys) :
    Set.range ((forms b).stages.obj p).center.incl =
      (realInvariants ((lie b t).model p) : Set ((forms b).stages.obj p).R) :=
  hc _ _ (parameter p).valid

theorem combined_lifts (r : RowFrame T)
    (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T) :
    Lifts S.center A.center r.w r.w' ∧ Lifts A.center S.center r.w' r.w := by
  obtain ⟨a,e⟩ := hr
  let := a
  change TransferAt b hAtlas t h (actualChoices b) r at e
  cases e with
  | atRow i hx =>
    exact history_lifts b hAtlas t h (actualChoices b) _ (TransferAt.atRow i hx)
      ((lie b t).model i.p) ((lie b t).model i.p.tail)
      (painted_indices b t hc i.p) (painted_indices b t hc i.p.tail)

theorem transfer_of_indices_and_tests
    (test : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x} (r : RowFrame a),
      r ∈ (combinedList b hAtlas t h c).fullLifts a →
      ∃ (v : ModelAt S) (v' : ModelAt A)
        (H : v.HarishChandra S.center) (H' : v'.HarishChandra A.center), BMSZ.Howe.CenterTransfer.Tests H H' r.w r.w') :
    Transfers (combinedList b hAtlas t h c) :=
  registered_transfer _ test (fun r hr ↦ (combined_lifts b hAtlas t h c hc r hr).1)

end BMSZ.Theory.GoodIntegral.Actual
