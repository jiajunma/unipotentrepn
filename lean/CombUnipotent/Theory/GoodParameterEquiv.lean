import CombUnipotent.Theory.GoodParameterLabel

/-! # Agreement of chart labels and the literal action classes, before counting -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

namespace Catalog
variable {D : LocalData} {M : Models}
  (b : Catalog D M) (r : M.Registered) (k : Parameter)

/-- Duflo alone suffices to carry out the comparison of membership
tests. The counting problem has not yet been introduced. -/
theorem ideal : FullIdeal D (b.position k r) (b.stage k).ideal :=
  .single (.maximal _
    (TypeAPacket.maximal_spec (b.realForm k).duflo
      (b.character k)).1 rfl)

variable (a : SmoothCategory (M.representatives r.stable) (b.charts r))

def indices : ((b.position k r).packet (b.stage k).ideal).U ≃
    (b.charts r).Unip k.xs k.s k.z :=
  Equiv.subtypeEquivRight (Position.killed_belongs (a.differentiated (b.position k r))
    (.maximal _ (TypeAPacket.maximal_spec (b.realForm k).duflo (b.character k)).1 rfl))

include a in
theorem representatives :
    Paper.Representatives (b.Special r k) ((b.position k r).packet (b.stage k).ideal).rep :=
  Paper.other (GoodTower.paper (M.representatives r.stable) k.s k.z)
    (a.differentiated (b.position k r)) _

def equivalence : (b.charts r).Unip k.xs k.s k.z ≃ Paper.Classes (b.Special r k) :=
  (b.indices r k a).symm.trans (b.representatives r k a).equivalence

theorem compare (x : (b.charts r).Unip k.xs k.s k.z) :
    ∃ h : b.Special r k (M.rep k.s k.z x.val),
      b.equivalence r k a x = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z x.val,h⟩ :=
  ⟨(b.representatives r k a).member ((b.indices r k a).symm x),rfl⟩

end Catalog

end BMSZ.Theory.GoodParameter
