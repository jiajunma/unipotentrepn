import CombUnipotent.Howe.Consequences
import CombUnipotent.Howe.RowSource
import CombUnipotent.Theory.GoodIntegralActualScope

/-!
# The joint Howe input on every registered history of JAMS §10

The previous series supplies completeness and the computed cycle.
The selected oscillator is the one used to construct the row frame.
No hypothesis on the joint maps or on the current full lift is needed.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b) [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

theorem history_source (i : Index (forms b).stages)
    {X : Smooth ((forms b).stages.obj i.p.tail)} (hx : Series i.p.tail X)
    (χ : UnitaryCharacter ((forms b).stages.obj i.p.tail).G) :
    ClassicalGroup.CompactSource ((forms b).stages.obj i.p.tail).toClassicalGroup (χ.twist X.π) := by
  have a := hx.theorem_10_9.1
  have hv := a.cycle
  rw [(forms b).cycles i.p.tail] at hv
  exact compact_twist χ hv.1 a.complete

theorem joint_howe {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}
    (r : RowFrame T) (hr : r ∈ (scope b hAtlas t h F).fullLifts T) : RowFrame.Quotients T := by
  change TransferAt b hAtlas t h F r at hr
  cases hr with
  | atRow i hx =>
    intro hn hs _
    let m := row b hAtlas t h F i
    exact first_joint m.Z.family _ m.same (history_source b i hx _) hs

end BMSZ.Theory.GoodIntegral.Actual
