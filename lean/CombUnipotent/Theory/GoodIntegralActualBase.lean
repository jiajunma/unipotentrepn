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

variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (i : Index (forms b).stages)

theorem scoped_at :
    (row b hAtlas t h F i).Scoped ((lie b t).model i.p) ((lie b t).model i.p.tail)
      ((lie b t).hc i.p.tail) (scope b hAtlas t h F) (continuousNeg b hAtlas t h) :=
  ⟨OrbitAt.atRow (t := t) i,fun _ hX ↦ TransferAt.atRow (t := t) (h := h) (F := F) i hX⟩

def base := (row b hAtlas t h F i).base ((lie b t).model i.p) ((lie b t).model i.p.tail)
  ((lie b t).hc i.p.tail) (scoped_at b hAtlas t h F i)

theorem normalized_problem :
    (base b hAtlas t h F i).problem (nativeFactors (base b hAtlas t h F i) (F i).u) =
      (F i).problem := rfl

end BMSZ.Theory.GoodIntegral.Actual
