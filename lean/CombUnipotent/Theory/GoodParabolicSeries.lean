import CombUnipotent.Theory.GoodParabolicChart

/-! # Principal data from the actual smooth source and the parabolic model -/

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

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

namespace Chart

variable {domain : LiftDomain} (m : Chart D W b c p hd domain)
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))

include e hv hc

theorem principal (X : Smooth (L.obj p.tail)) (h : W.Admits C L domain p.tail X) :
    PrincipalAt (L.labels p) (L.labels p.tail) hd m.Z.family X := by
  have he := GoodDirections.exponentials _ a hv
  exact parabolic_principal _ _ _ m.Z a e h.series.theorem_10_9.1 he
    (GoodGrowth.sobolev h.series he hc) (GoodGrowth.series h.series) (m.comparison X h)

def family : GoodDifferential.Family D W b c p hd domain where
  U := m.U
  R := m.R
  F := m.Z.family
  same := m.same
  oscillator := m.oscillator
  tests := m.Z.tests
  readings := m.Z.readings
  scope X r := ⟨m.action,m.tests,m.registered,m.scope X r⟩
  principal := m.principal a e hv hc

theorem data (X : Smooth (L.obj p.tail)) (h : W.Admits C L domain p.tail X) :
    ∃ w : Witness X, m.Z.family.PrincipalData X.π w.pair (L.obj p.tail).cycle :=
  (m.family a e hv hc).doubled.principal_data X h

end Chart

end BMSZ.Theory.GoodParabolic
