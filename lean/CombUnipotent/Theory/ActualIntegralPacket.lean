import CombUnipotent.Theory.ActualIntegralAlong
import CombUnipotent.Theory.GoodParabolicApplication

/-! # The registered plan used by the actual packet labels -/

noncomputable section

namespace BMSZ.Theory.GoodParabolic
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
open GoodDifferential

namespace Data
attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)

/-- This is the construction model used to define the labels of the good packet. -/
def packetModel : ConstructionModel (GoodPrimitive.Data.scope b r) (b.charts r) :=
  let q := (m.groups.rows m.families).rows.rows.rows
  q.rows.model q.spaces

theorem packet_stages : m.packetModel.stages = b.stages := rfl

theorem packet_label (k : Parameter) (t : Labels k.xs k.s k.z) :
    (m.groups.rows m.families).label k t = (m.packetModel.lift k.orbit k.z t).val := rfl

include m in
theorem registered : RegisteredPlan (GoodPrimitive.Data.scope b r) b.stages :=
  m.packetModel.rows

theorem packet_plan : m.registered.plan = m.packetModel.rows.plan := rfl

variable {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

abbrev DoubledChart :=
  Chart D (M.tensors r.stable) (b.coordinates r m.groups.pairs)
    ((Catalog.category r m.groups.smooth).continuous_neg
      (Catalog.components r m.groups.smooth)) p hd .fixed

/-- Every chart supplied at this row gives the comparison on the
very source used to compute the packet. -/
theorem all_charts (q : m.DoubledChart p hd) :
    q.OnPlan
      (c := (Catalog.category r m.groups.smooth).continuous_neg (Catalog.components r m.groups.smooth))
      (D₀ := GoodCharacter.expanded (GoodPrimitive.expanded D)) m.registered :=
  q.on_plan
    (c := (Catalog.category r m.groups.smooth).continuous_neg (Catalog.components r m.groups.smooth))
    (b.covers p.tail) (b.cycles p.tail)
    (m.velocity _ _ (parameter p.tail).valid) (m.topology p.tail)
    (b.covers p) (b.cycles p) m.registered

theorem chart_exists :
    ∃ q : m.DoubledChart p hd,
      q.OnPlan
        (c := (Catalog.category r m.groups.smooth).continuous_neg (Catalog.components r m.groups.smooth))
        (D₀ := GoodCharacter.expanded (GoodPrimitive.expanded D)) m.registered := by
  obtain ⟨q⟩ := m.charts p hd
  exact ⟨q,m.all_charts p hd q⟩

end Data

end BMSZ.Theory.GoodParabolic
