import CombUnipotent.Howe.CenterSignatures
import CombUnipotent.Theory.GoodIntegralActualScope

/-! # The canonical oscillator row has all required registrations -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (i : Index (forms b).stages)

include t in
/-- The full group at a painted stage uses the prescribed matrix
coordinates, including the diagram action in even orthogonal type. -/
theorem matrixCenter {xs : DualPart} (p : Paint xs) :
    MatrixCenter ((forms b).stages.obj p) := by
  let u := (lie b t) _ _ (parameter p).valid
  exact ⟨(lie b t).model p, Paper.Howe.StandardCenter.of_indexed (c := (lie b t).hc p)
    u.normalized (BMSZ.Howe.CenterIndex.indexed_center u.toAtGroup u.normalized)⟩

theorem scoped_at :
    (row b hAtlas t h F i).Scoped ((lie b t).model i.p) ((lie b t).model i.p.tail)
      ((lie b t).hc i.p.tail) (scope b hAtlas t h F) (continuousNeg b hAtlas t h) := by
  refine ⟨OrbitAt.atRow (t := t) i, fun _ hX ↦
    ⟨TransferAt.atRow (t := t) (h := h) (F := F) i hX, matrixCenter b t i.p,
      matrixCenter b t i.p.tail, ?_⟩⟩
  let m := row b hAtlas t h F i
  exact Paper.Howe.placed_lines m.Z.family _ m.same

def base := (row b hAtlas t h F i).base ((lie b t).model i.p) ((lie b t).model i.p.tail)
  ((lie b t).hc i.p.tail) (scoped_at b hAtlas t h F i)

theorem normalized_problem :
    (base b hAtlas t h F i).problem (nativeFactors (base b hAtlas t h F i) (F i).u) =
      (F i).problem := rfl

end BMSZ.Theory.GoodIntegral.Actual
