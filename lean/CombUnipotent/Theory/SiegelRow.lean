import CombUnipotent.Theory.GoodOscillatorData
import CombUnipotent.Theory.SiegelClassificationLabels
import CombUnipotent.Theory.SiegelClassificationMixed

/-! # One statement of the integral classification at every admissible dual orbit and real form -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodSiegel

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered} (m : Data b r)

open MixedParameter
open GoodSiegel.Data

/-- Three disjoint input cases. No induction representation or analytic
comparison at a flag is requested for an excluded signature. -/
inductive Row : {xs : DualPart} → {s : Kind} → DualOrbit xs (root s) → Signs → Type 1 where
  | good (k : Parameter) (w : b.Wall r k) : Row k.orbit.dualOrbit k.z
  | mixed (k : Key) {f : Key → Bool} {L : A.Linear}
      {F : TypeAPacket.Linear.Family L} {d : Segment.Data F}
      {p : Flag (enlarged b) k} (H : Direct (enlarged b) r f k d p)
      (o : Second (enlarged b) r f k
        (MixedParameter.scope (enlarged b) r))
      (h : OnGroup (enlarged b) k)
      (t : (H.matrix.family m.realized o h).Registered)
      (u : Langlands.BlockData.Models (H.matrix.family m.realized o h).ambient) :
      Row k.orbit k.z
  | outside (k : Key) {f : Key → Bool} (hn : ¬Fits k.xs k.s k.z)
      (o : Second b r f k (MixedParameter.scope b r))
      (w : Boundary (MixedParameter.scope b r) k
        ((MixedParameter.charts b r f).Unip k.xs k.s k.z)) :
      Row k.orbit k.z

namespace Row
variable {m} {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} (v : Row m q z)

def special : Action (M.G s z) → Prop := by
  cases v with
  | good k _ => exact b.Special r k
  | mixed k _ _ _ _ _ | outside k _ _ _ => exact intrinsic b k

theorem form (v : Row m q z) : Counting.Form xs s z := by
  cases v with
  | good k _ => exact k.form
  | mixed k _ _ _ _ _ | outside k _ _ _ => exact k.form

def integral : Induced q z → Action (M.G s z) → Prop := by
  cases v with
  | good k _ => exact fun x ↦ m.SingleHaar k (no_bad _ k.orbit k.z x)
  | @mixed k f L F d p H _ _ _ _ =>
    exact fun x ↦ m.InducedHaar H (Equiv.cast (induction_labels p.fits) x)
  | outside _ _ _ _ => exact fun _ _ ↦ False

end Row
end GoodSiegel

end BMSZ.Theory
