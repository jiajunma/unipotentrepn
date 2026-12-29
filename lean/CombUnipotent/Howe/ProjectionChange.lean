import CombUnipotent.Howe.ProjectionDiagram

/-!
# The top cycle under isomorphism and the target sign

Use exactness along the actual intertwiner. On the target side
the character permutes marked generators and preserves the weak
multiplicity, without an effectivity assumption on the input.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult

theorem match_reading {G : Type} [Group G] {X Y : Action G}
    (C : Associated.{0} G) (i : Action.Match X Y) {v : MarkedCycle}
    (hv : C.has (operators X) v) : C.has (operators Y) v := by
  have ho : IsOpenMap i.f := i.top.isOpenMap (by rw [Set.range_eq_univ.mpr i.onto]; exact isOpen_univ)
  obtain ⟨a,b,ha,hb,h⟩ := C.exact (r := operators Y) hv i.f ho i.onto i.intertwines
  have : Subsingleton i.f.ker := by
    refine ⟨fun x y ↦ Subtype.ext (i.top.injective ?_)⟩
    exact (show i.f x.val = 0 from x.prop).trans (show i.f y.val = 0 from y.prop).symm
  rw [h,C.zero ha,zero_add]
  exact hb

theorem match_cycle_iff {G : Type} [Group G] {X Y : Action G}
    (C : Associated.{0} G) (i : Action.Match X Y) {v : MarkedCycle} :
    C.has (operators X) v ↔ C.has (operators Y) v :=
  ⟨match_reading C i,match_reading C (TypeAPacket.inverse i)⟩

theorem output_strict (e : Bool) : StrictMono (outputMap e) := by
  intro a b h
  rw [← sub_pos,← map_sub]
  apply map_positive _ (sub_pos.mpr h)
  rintro ⟨_,E,rfl⟩ _
  change 0 < outputMap e (generator E)
  cases e
  · exact generator_pos E
  · change 0 < linearTwist 1 (-1) (generator E)
    rw [twist_generator]
    exact generator_pos _

theorem forget_output (e : Bool) (v : MarkedCycle) :
    MYD.forget (outputMap e v) = MYD.forget v := by
  have h : MYD.forget.comp (outputMap e) = MYD.forget := by
    cases e
    · rfl
    · exact forget_twist (.inl rfl) (.inr rfl)
  exact DFunLike.congr_fun h v

theorem total_output (e : Bool) (v : MarkedCycle) : total (outputMap e v) = total v := by
  rw [total,LinearMap.comp_apply,forget_output]
  rfl

end BMSZ.Theory.Paper.Howe
