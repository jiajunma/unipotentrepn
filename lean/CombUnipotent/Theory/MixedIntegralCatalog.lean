import CombUnipotent.Theory.GoodSiegelUnitarity
import CombUnipotent.Theory.MixedParameterDirectDistinct

/-! # Use the Siegel integral at the residual group of normalized induction -/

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

namespace GoodSiegel.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)

/-- The new tests concern only characters or small primitive ideals.
The groups and their coordinates are preserved. -/
abbrev enlarged (b : Catalog D M) :=
  GoodCharacter.catalog (GoodPrimitive.catalog b)

omit hCharacterAction hPrimitive in
include m in
theorem realized : (enlarged b).Realized r := by
  let q := (m.parabolic.groups.rows m.parabolic.families).rows.rows.rows
  exact ⟨q.smooth,q.pairs,q.spaces,q.rows⟩

theorem same_model :
    MixedParameter.originalModel m.realized = m.parabolic.packetModel := rfl

theorem same_label (i : Parameter) (x : Labels i.xs i.s i.z) :
    m.realized.label i x = label i m.parabolic x := rfl

theorem same_plan :
    (MixedParameter.originalModel m.realized).rows.plan = m.parabolic.registered.plan := rfl

omit hCharacterAction hPrimitive hSmoothVectors in
theorem same_ideal (k : MixedParameter.Key) :
    MixedParameter.intrinsic (enlarged b) k = MixedParameter.intrinsic b k := rfl

end GoodSiegel.Data

end BMSZ.Theory
