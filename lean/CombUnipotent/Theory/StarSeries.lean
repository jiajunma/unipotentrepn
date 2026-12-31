import CombUnipotent.Theory.OrdinaryExhaust

/-! # From the two quaternionic series to the marked and unmarked orbit parameters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Orbit.MYD _root_.ILS _root_.Quaternionic

variable {T : Tower} {C : Charts T} {xs : DualPart} {s : Kind} {z : Signs}

/-- An actual analytic input to the series with its two signature
coordinates and its weak cycle identified. -/
structure StarInput (xs : DualPart) (s : Kind) (z : Signs) (v : SYD.Cycle) where
  p : Paint xs
  kind : p.kind = s
  sign : p.sign = z
  prediction : p.cycle = putMarks v

def starInput (h : OrbitInput xs (root s)) (hq : quaternionic s) (z : Signs)
    (t : Labels xs s z) : StarInput xs s z (starEquiv h hq z t).val := by
  cases s with
  | Cstar =>
    let x : {t : ExtC xs // t.2.sign = z} := (extendedEquiv h z).symm t.1
    refine ⟨.symp h x.val,rfl,x.property,?_⟩
    exact markedC_eq h x.val
  | Dstar =>
    let x : {t : ExtD xs // t.2.signature = z} := (extendedEquiv h z).symm t.1
    refine ⟨.orth h x.val,rfl,x.property,?_⟩
    exact markedD_eq h x.val
  | B | C | D | M => contradiction

/-- Name each quaternionic series in the same tower of classes. -/
structure StarSeries (M : LiftPlan) (C : Charts T) where
  rep : ∀ {ys : DualPart} (p : Paint ys), quaternionic p.kind → T.A
  models : ∀ {ys : DualPart} (p : Paint ys) (h : quaternionic p.kind),
    C.Presents (M.rep p) (rep p h)

namespace StarSeries
variable {M : LiftPlan} (m : StarSeries M C)
  (h : OrbitInput xs (root s)) (hq : quaternionic s) (z : Signs)

def parameter (t : Labels xs s z) : T.A :=
  let q := starInput h hq z t
  m.rep q.p (q.kind.symm ▸ hq)

theorem entry (t : Labels xs s z) :
    C.Entry xs s z (m.parameter h hq z t) (putMarks (starEquiv h hq z t).val) := by
  let q := starInput h hq z t
  have H := Charts.fromSeries (m.models q.p (q.kind.symm ▸ hq))
  change C.Entry xs q.p.kind q.p.sign (m.parameter h hq z t) q.p.cycle at H
  rwa [q.kind,q.sign,q.prediction] at H

def lift (t : Labels xs s z) : C.Unip xs s z :=
  ⟨m.parameter h hq z t,(m.entry h hq z t).belongs⟩

def weak {z : Signs} (C : Charts T) (a : C.Unip xs s z) : SYD.Cycle := forget (C.ac xs s z a.val)

theorem diagram (t : Labels xs s z) :
    weak C (m.lift h hq z t) = (starEquiv h hq z t).val := by
  change forget (C.ac xs s z (m.parameter h hq z t)) = _
  rw [(m.entry h hq z t).cycle,forget_putMarks]

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

theorem theorem_3_16 (a : Full D (C.Unip xs s z) xs s z) :
    C.Classification xs s z (m.lift h hq z) (fun t ↦ putMarks (starEquiv h hq z t).val) ∧
    Function.Injective (weak C (xs := xs) (s := s) (z := z)) ∧
    Set.range (weak C (xs := xs) (s := s) (z := z)) = Fibre s (bvCols xs (root s)) z := by
  obtain ⟨hb,hc,hi,hr⟩ :=
    a.quaternionic h hq (m.lift h hq z) (weak C) (m.diagram h hq z)
  exact ⟨Charts.classify ⟨hb,hc⟩ (m.entry h hq z),hi,hr⟩

end StarSeries

end BMSZ.Theory
