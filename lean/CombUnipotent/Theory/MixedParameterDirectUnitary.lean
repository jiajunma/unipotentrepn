import CombUnipotent.Theory.MixedParameterDirectLift

/-! # Unitarity at the two inputs before the ambient comparison -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Lift
open Orbit.MYD _root_.ILS
variable {xs : DualPart} {s : Kind} {T : Tower} {C : Charts T} {M : LiftPlan}
  (g : GoodPacket M C) (h : OrbitInput xs (root s)) (z : Signs) (t : Labels xs s z)

theorem simple : (rep g h z t).Simple :=
  TypeAPacket.matched_simple (TypeAPacket.inverse (compare g h z t))
    (g.theorem_3_16_a h z t).belongs.irr.2

theorem unitary : UnitaryLift.Unitarizable (rep g h z t) :=
  TypeAPacket.matched_unitary (compare g h z t) (simple g h z t)
    (g.theorem_3_16_a h z t).unitary

end Lift

theorem induces.unitary {s : Kind} {q : Bool} {xs : DualPart}
    {G H : Type} [_root_.Group G] [_root_.Group H]
    {X : Action (GLUnitary.Group q xs)} {Y : Action H} {Z : Action G}
    (d : induces s X Y Z) (a : UnitaryLift.Unitarizable X)
    (b : UnitaryLift.Unitarizable Y) (i : Z.Simple) : UnitaryLift.Unitarizable Z := by
  unfold induces at d
  split at d
  · obtain ⟨e,m⟩ := d
    exact m.unitarizable (GLUnitary.covered_unitary e a) b i
  · exact d.unitarizable a b i

namespace Direct
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p)
  (v : b.Realized r)

theorem unitary (x : Paints k) (i : (H.action (H.input v x)).Simple) :
    UnitaryLift.Unitarizable (H.action (H.input v x)) :=
  (H.from_lift v x).unitary (d.series.unitarizable _)
    (Lift.unitary (originalModel v).packet k.orbit.good _ x.2) i

end Direct

end BMSZ.Theory.MixedParameter
