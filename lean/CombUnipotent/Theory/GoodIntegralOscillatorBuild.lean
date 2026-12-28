import CombUnipotent.Theory.GoodIntegralOscillatorFamily

/-! # Every painted step supplies a family of actual diagrams from its two covers -/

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

open SignatureData

variable {L : Stages} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
  {hd : 2 ≤ (L.obj p).sig.dim} (h : Rallis.ClassicalInput)

abbrev program (L : Stages) (p : Paint (x :: xs)) (hd : 2 ≤ (L.obj p).sig.dim) :=
  p.program (L.labels p) (L.labels p.tail) hd

def ofRaw (z : Raw (program L p hd)) : Input L p hd :=
  ⟨_,_,z.diagrams h,selected_eq _⟩

def build (L : Stages) (p : Paint (x :: xs)) (hd : 2 ≤ (L.obj p).sig.dim)
    (hs : (L.obj p).toClassicalGroup.CoverData)
    (ha : (L.obj p.tail).toClassicalGroup.CoverData) : Input L p hd :=
  ofRaw h (raw (program L p hd) hs ha (GoodOscillator.dual_type (L.labels p) (L.labels p.tail)))

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)

def forPaint (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim) :
    Input b.stages p hd :=
  build h _ p hd (b.covers p) (b.covers p.tail)

theorem forPaint_large (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim) :
    (forPaint h b p hd).R.sig = doubled (b.stages.obj p).sig :=
  signature _

theorem forPaint_small (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim) :
    (forPaint h b p hd).U.sig = last (program b.stages p hd) :=
  signature _

theorem forPaint_selected (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim) :
    (forPaint h b p hd).Z.S (picked (program b.stages p hd)) =
      (b.stages.obj p).toClassicalGroup :=
  (forPaint h b p hd).same

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
