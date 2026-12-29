import CombUnipotent.Theory.GoodIntegralActualFlag

/-! # The full quotient and its orbit frame on a prescribed doubled row -/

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
  (i : Index (forms b).stages)

abbrev placeOnTower :=
  (forms b).coordinates (registered b hAtlas) (groups b t h).pairs

def row : GoodOscillator.Row ((OscillatorChoice.models b).tensors (registered b hAtlas).stable)
    (placeOnTower b hAtlas t h) i.p i.hd :=
  OscillatorChoice.row (underlying b) (registered b hAtlas) _ (F i).a

abbrev comp := Catalog.components (registered b hAtlas) (groups b t h).smooth

theorem continuousNeg : (comp b hAtlas t h).ContinuousNeg :=
  (Catalog.category (registered b hAtlas) (groups b t h).smooth).continuous_neg (comp b hAtlas t h)

def orbit : OrbitFrame ((forms b).stages.obj i.p) :=
  orbitFrame ((lie b t).model i.p)

def full (X : Smooth ((forms b).stages.obj i.p.tail)) :=
  let L := (forms b).stages
  let m := row b hAtlas t h F i
  let a := lie b t
  GoodDifferential.frame (L.labels i.p) (L.labels i.p.tail) i.hd m.Z.family m.same m.Z.tests
    ((comp b hAtlas t h).last (continuousNeg b hAtlas t h) (L.labels i.p) ((placeOnTower b hAtlas t h).out i.p))
    X (m.derived (a.model i.p) (a.model i.p.tail) (a.hc i.p.tail)) (orbit b t i)

end BMSZ.Theory.GoodIntegral.Actual
