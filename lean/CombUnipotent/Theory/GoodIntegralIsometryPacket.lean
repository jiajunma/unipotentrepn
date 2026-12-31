import CombUnipotent.Theory.GoodIntegralIsometryPlan
import CombUnipotent.Theory.ActualIntegralPacket

/-! # Normalized charts for the very recursion defining the packet labels -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

open GoodCoinvariant GoodParameter

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : GoodParabolic.Data b r)
  {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

def PacketComparison (q : m.DoubledChart p hd) : Prop :=
  let t := m.registered.plan.next p
  let a := q.selectedLift
    (c := (Catalog.category r m.groups.smooth).continuous_neg
      (Catalog.components r m.groups.smooth))
    (m.registered.plan.rep p.tail)
  let w := chain m.registered.plan p.tail
  let s := b.stages.labels p
  let u := b.stages.labels p.tail
  Prepared s u hd q.Z.family a w ∧
    Nonempty (Aligned t a w (chain m.registered.plan p) (p.program s u hd))

theorem packet_comparison (q : m.DoubledChart p hd) : PacketComparison m p hd q :=
  normalized_on_plan
    (c := (Catalog.category r m.groups.smooth).continuous_neg
      (Catalog.components r m.groups.smooth))
    (D₀ := GoodCharacter.expanded (GoodPrimitive.expanded D)) q
    (b.covers p.tail) (b.cycles p.tail)
    (m.velocity _ _ (parameter p.tail).valid) (m.topology p.tail)
    (b.covers p) (b.cycles p) m.registered

theorem packet_chart :
    ∃ q : m.DoubledChart p hd, PacketComparison m p hd q := by
  obtain ⟨q⟩ := m.charts p hd
  exact ⟨q,packet_comparison m p hd q⟩

end BMSZ.Theory.GoodIntegral
