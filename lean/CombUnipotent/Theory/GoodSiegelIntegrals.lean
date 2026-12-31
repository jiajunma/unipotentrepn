import CombUnipotent.Theory.GoodSiegelRepresentative
import CombUnipotent.Theory.GoodIntegralIsometryPacket

/-! # The same registered Siegel factors and Haar integrals on every row of the packet -/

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
  (m : Data b r) (k : Parameter)

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

/-- The normalized oscillator of the actual lift and the oscillator in
a registered Siegel chart give the same integrals on the completed tensor. -/
def Doubled : Prop :=
  ∃ (z : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r m.groups.pairs)
    ((Catalog.category r m.groups.smooth).continuous_neg
      (Catalog.components r m.groups.smooth)) p hd)
    (P : z.Z.family.SiegelFactors) (h : z.Sections P .fixed),
    PacketComparison m.parabolic p hd (z.chartAt P h)

theorem doubled : m.Doubled p hd := by
  obtain ⟨z,P,h⟩ := m.charts p hd
  exact ⟨z,P,h,packet_comparison m.parabolic p hd (z.chartAt P h)⟩

theorem every_row (v : Witness (m.parabolic.registered.plan.rep p.tail)) :
    Nonempty ((m.parabolic.registered.plan.next p).Integral v) ∧
      ∀ I : (m.parabolic.registered.plan.next p).Integral v,
        (m.parabolic.registered.plan.next p).Identifies I :=
  m.parabolic.registered.plan.integral p v

end GoodSiegel.Data

end BMSZ.Theory
