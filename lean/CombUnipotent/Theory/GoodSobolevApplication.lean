import CombUnipotent.Theory.GoodSobolevCriterion
import CombUnipotent.Theory.GoodParabolicApplication

/-! # The real parabolic model with a smooth-vector globalization input -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

open GoodTower GoodCoinvariant GoodParameter GoodDifferential
open _root_.ACResult _root_.ILS Orbit.MYD

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered)

/-- The Harish-Chandra input is now only a statement about the
vectors of the completion, without a topology comparison. -/
structure Data : Prop where
  groups : Groups b
  velocity : GoodDirections.Velocities b
  vectors : ∀ {xs : DualPart} (p : Paint xs), Globalization (b.stages.obj p)
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    Nonempty (GoodParabolic.Chart D (M.tensors r.stable) (b.coordinates r groups.pairs)
      ((Catalog.category r groups.smooth).continuous_neg
        (Catalog.components r groups.smooth)) p hd .fixed)

namespace Data
variable {b r} (m : Data b r) (k : Parameter)
include m

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem parabolic : GoodParabolic.Data b r :=
  ⟨m.groups,m.velocity,fun p ↦
    topology_of_globalization (m.velocity.painted p) (m.vectors p),m.charts⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem row
    (w : b.Wall r k) : Paper.Row (GoodPrimitive.Data.scope b r)
    (b.Special r k) (Construction.count k.xs k.s k.z) :=
  m.parabolic.row k w

end Data

end BMSZ.Theory.GoodSobolev
