import CombUnipotent.Theory.GoodIntegralActualLift

/-! # Exact domains of the external theorems for a fixed set of flags -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

inductive OrbitAt : {S : Stage} → OrbitFrame S → Prop where
  | atRow (i : Index (forms b).stages) : OrbitAt (orbit b t i)

inductive TransferAt : {S A : Stage} → {x : ℕ} → {X : Smooth A} →
    {a : Theta S X x} → RowFrame a → Prop where
  | atRow (i : Index (forms b).stages) {X : Smooth ((forms b).stages.obj i.p.tail)}
      (hx : Series i.p.tail X) : TransferAt (full b hAtlas t h F i X)

/-- The only sources for transfer are the induction hypotheses. The
Siegel spaces are the normalized compact models constructed on each flag. -/
def scope : LocalData :=
  { core b with
    globalizations := {S | ∃ (xs : DualPart) (p : Paint xs), (forms b).stages.obj p = S}
    orbitFrames := fun _ ↦ {u | OrbitAt b t u}
    fullLifts := fun _ ↦ {r | TransferAt b hAtlas t h F r}
    siegel := Set.range fun i ↦ (F i).problem }

theorem siegel_iff (P : ClassicalGroup.Family.SiegelProblem) :
    P ∈ (SiegelRegistered.trim (scope b hAtlas t h F)).siegel ↔
      (∃ i, (F i).problem = P) ∧ ¬ SiegelRegistered.endpoint P := Iff.rfl

theorem parabolics : (scope b hAtlas t h F).parabolics = D.parabolics := rfl

end BMSZ.Theory.GoodIntegral.Actual
