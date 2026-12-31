import CombUnipotent.Theory.WavefrontHistory

/-! # The summand and geometric row from one comparison on the shorter history -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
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

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {X Y : Smooth (L.obj p.tail)}

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

def Once.summand (q : Once m P) (u : Covers L) (hx : Prefix W C L p.tail X)
    (g : ChartsAt m P X) :
    Summand (W.bind C D) (L.labels p) (L.labels p.tail) hd X where
  U := m.U
  R := m.R
  F := m.Z.family
  same := m.same
  tests := m.Z.tests
  readings := m.Z.readings
  last := d.last c (L.labels p) (b.out p)
  d := m.action.differential _ (incoming (L.labels p) (L.labels p.tail) hd m.Z.family) X
  scope := row_registered m hx.series
  principal := g.principal m P a e hv hc (q.at_prefix m P u hx) hx.series

include e hv hc ez in
theorem Once.model (q : Once m P) (u : Covers L)
    (hx : RegisteredPrefix (W.bind C D) L p.tail X) (g : ChartsAt m P X) :
    ∃ t : Theta (L.obj p) X x, ModelRow (W.bind C D) (L.labels p) (L.labels p.tail) t := by
  obtain ⟨t,v⟩ := (q.summand m P a e hv hc u (Prefix.of_registered hx) g).row
    z ez (L.predecessor p.tail)
  exact ⟨t,v.model a e z ez hx.series.theorem_10_9.1⟩

end BMSZ.Theory.WavefrontRow
