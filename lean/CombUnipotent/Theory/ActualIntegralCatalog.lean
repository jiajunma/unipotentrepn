import CombUnipotent.Theory.ActualIntegralCompare
import CombUnipotent.Theory.GoodIntegralApplication

/-! # The two integrals on every chart of a packet label -/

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
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)
open IntegralLabel
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient
variable {xs : DualPart} {x : ℕ} {s : Kind} {z : Signs} {y : M.A} {v : MarkedCycle}

section
variable (p : Paint (x :: xs)) (e : Fin 2) (hd : 2 ≤ (b.stages.obj p).sig.dim)

def ChartCycles (v : MarkedCycle) : Prop :=
  Nonempty (m.DoubledChart p hd) ∧ ∀ q : m.DoubledChart p hd,
    Compared p e m.registered.plan hd q.Z.family (b.covers p)
      (q.selectedLift
        (c := (Catalog.category r m.groups.smooth).continuous_neg (Catalog.components r m.groups.smooth))
        (m.registered.plan.rep p.tail)) v

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem chart_cycles
    (h : GoodIntegral.Matched m.registered.plan (b.charts r) s z y v p e) :
    m.ChartCycles p e hd ((b.charts r).ac (x :: xs) s z y) := by
  refine ⟨m.charts p hd,fun q ↦ ?_⟩
  obtain ⟨ht,i,_,_,hi⟩ := m.all_charts p hd q
  exact IntegralLabel.compare p e m.registered.plan hd q.Z.family (b.covers p) _ h
    (characterLaw_reset (m.registered.stages p)) (b.cycles p) q.Z.readings ht hi

end

/-- A nonempty painting has a quotient integral, including the small rows.
The doubled comparison is used precisely in defining dimension at least two. -/
def FinalCycles : {ys : DualPart} → Paint ys → Fin 2 → MarkedCycle → Prop
  | [], p, e, v =>
    FamilyBounds.Realized (b.covers p) (SquareRoot.orbit p)
      (IntegralLabel.signed (b.stages.obj p) e (m.registered.plan.rep p).π) v
  | _ :: _, p, e, v =>
    let P := m.registered.plan
    (∀ w : Witness (P.rep p.tail), Nonempty ((P.next p).Integral w) ∧
      (∀ I : (P.next p).Integral w,
        FamilyBounds.Realized (b.covers p) (SquareRoot.orbit p)
          (IntegralLabel.signed (b.stages.obj p) e ((P.next p).quotient w I)) v)) ∧
    ∀ hd : 2 ≤ (b.stages.obj p).sig.dim, m.ChartCycles p e hd v

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem final_cycles {p : Paint xs} {e : Fin 2}
    (h : GoodIntegral.Matched m.registered.plan (b.charts r) s z y v p e) :
    m.FinalCycles p e ((b.charts r).ac xs s z y) := by
  have d := characterLaw_reset (m.registered.stages p)
  cases xs with
  | nil =>
    obtain ⟨eq,hu⟩ := IntegralLabel.has h d
    rw [eq]
    change (b.stages.obj p).cycles.has _ _ at hu
    rw [b.cycles p] at hu
    exact FamilyBounds.realized _ hu
  | cons x xs =>
    exact ⟨fun w ↦ ⟨(m.registered.plan.integral p w).1,
      IntegralLabel.quotient h d (b.covers p) (b.cycles p) w⟩,fun hd ↦ m.chart_cycles p e hd h⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
/-- The very same painting and determinant used in the coefficient
formula compute the stabilizer cycles, before invoking the count. -/
theorem label_cycles (k : Parameter) (t : Labels k.xs k.s k.z) :
    let y := GoodIntegral.label k m t
    let v := (b.charts r).ac k.xs k.s k.z y
    v = GoodPacket.prediction k.orbit k.z t ∧
      m.FinalCycles (GoodIntegral.source k.orbit k.z t) (GoodIntegral.twist k.z t) v := by
  have h := GoodIntegral.at_cycle m.packetModel.packet k.orbit k.z t
  exact ⟨(m.packetModel.packet.theorem_3_16_a k.orbit k.z t).cycle,
    m.final_cycles (s := k.s) (z := k.z) (y := GoodIntegral.label k m t)
      (v := (b.charts r).ac k.xs k.s k.z (GoodIntegral.label k m t)) h⟩

end Data

end BMSZ.Theory.GoodParabolic
