import CombUnipotent.Theory.GoodIntegralOscillatorFamily

/-! # Twists at the same intermediate signature share the same oscillator diagram -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

attribute [local instance] ClassicalGroup.locally

open Analysis.RootDensity Analysis.ActualMargins
open Orbit.MYD _root_.ILS _root_.ACResult

namespace SignatureData

variable {S A : Stage} (P : Program S A)

private theorem same_choice.{u} {X Y : Type u} (h : X = Y) (hx : Nonempty X) (hy : Nonempty Y) :
    HEq (Classical.choice hx) (Classical.choice hy) := by
  subst Y
  rfl

theorem same_group {i j : Source P} (e : i.val.1 = j.val.1) :
    atTest P i = atTest P j :=
  congrArg (intermediate S) (same_signature P i j e)

theorem same_entry (B : Block P) (hs : S.toClassicalGroup.CoverData)
    (hd : A.sig.kind = S.sig.kind.dual) {i j : Source P} (e : i.val.1 = j.val.1) :
    HEq (sample P B hs hd i) (sample P B hs hd j) :=
  same_choice (congrArg (Entry P B) (same_group P e)) _ _

private theorem entry_diagram {T T' : ClassicalGroup} {B : Block P}
    {x : Entry P B T} {y : Entry P B T'} (ht : T = T') (e : HEq x y) :
    HEq x.d y.d := by
  subst T'
  obtain rfl := eq_of_heq e
  rfl

theorem same_diagram (hs : S.toClassicalGroup.CoverData) (ha : A.toClassicalGroup.CoverData)
    (hd : A.sig.kind = S.sig.kind.dual) (h : Rallis.ClassicalInput)
    {i j : Source P} (e : i.val.1 = j.val.1) :
    HEq (((raw P hs ha hd).diagrams h).d i) (((raw P hs ha hd).diagrams h).d j) :=
  entry_diagram P (same_group P e)
    (same_entry P (Classical.choice (blocks P ha hd)) hs hd e)

end SignatureData
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
