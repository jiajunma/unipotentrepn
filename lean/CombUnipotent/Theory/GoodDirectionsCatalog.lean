import CombUnipotent.Theory.GoodDifferentialApplication
import CombUnipotent.Theory.GoodDirectionsVelocity

/-! # Full Lie generators across good-parity families -/

noncomputable section

namespace BMSZ.Theory.GoodDirections
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open Analysis.OpenCell.Compact
open GoodDifferential
open Analysis.Polar.Lie NormedSpace
open scoped Matrix.Norms.Operator

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- Real Lie directions chosen once for each real group, independently
of its partition, its Harish-Chandra character and the source of a lift. -/
def Canonical : Prop :=
  ∀ s z h, ∃ u : Generators (b s z h).base (b s z h).R,
    (b s z h).dirs = Generators.dirs (b s z h).cover u

def Velocities : Prop :=
  ∀ s z h, Full (b s z h).base (b s z h).dirs

variable {b}

theorem Canonical.velocities (hc : Canonical b) : Velocities b := by
  intro s z h
  obtain ⟨u,e⟩ := hc s z h
  rw [e]
  exact Generators.full _ _

variable [LocalAssumptions D]

theorem Velocities.painted (hc : Velocities b) {xs : DualPart} (p : Paint xs) :
    Bar.Exponentials (b.stages.obj p) :=
  exponentials _ (b.covers p) (hc _ _ (parameter p).valid)

theorem Velocities.stage (hc : Velocities b) (k : Parameter) :
    Bar.Exponentials (b.stage k) :=
  exponentials _ (b.realForm k).cover (hc _ _ k.valid)

end BMSZ.Theory.GoodDirections
