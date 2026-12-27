import CombUnipotent.Theory.MixedParameterSame

/-! # The parabolic family attached to normalized sections at the chosen flag -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Bundle
open Verified
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : Bundle b r f k c p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)

def prepared : Sections (catalog b) (registration r) f k c.problem :=
  .of_stable H.data o (in_chart b k r f h)

abbrev family := (H.prepared o h).family (originalCategory (realized v)) (originalModel (realized v))

theorem flag : (H.family v o h).P = p.P := rfl

theorem frame (x) : ((H.family v o h).frame x).P = p.P := rfl

theorem action_label (x) :
    (H.family v o h).ind x =
      H.label (Sections.source (b := b) (r := r) (f := f) (k := k) (L := c.problem) x) := rfl

/-- The reduced packet is computed using the same lifts as before
extending the local data by the verified linear entries. -/
theorem residual_label (x : Paints k) :
    ((H.prepared o h).pair (realized v) x).2.val = v.label (reducedParameter k p.fits) x.2 := by
  rw [Sections.pair_val]
  exact same_label v _ _

theorem residual_cycle (x : Paints k) :
    (b.charts r).ac (good k.xs k.s) k.s (reduced k.xs k.s k.z)
      ((H.prepared o h).pair (realized v) x).2.val =
        GoodPacket.prediction k.orbit.good (reduced k.xs k.s k.z) x.2 :=
  (H.prepared o h).pair_cycle (realized v) x

end Bundle

end BMSZ.Theory.MixedParameter
