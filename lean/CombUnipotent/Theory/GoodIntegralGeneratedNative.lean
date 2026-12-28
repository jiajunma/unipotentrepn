import CombUnipotent.Theory.GoodIntegralGeneratedSmall
import CombUnipotent.Theory.GoodIntegralCharacterDirect

/-! # Good filtrations for the full chosen family -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open FullBound
open Directional WavefrontRow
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
  (m : GoodParabolic.Base D W b c p hd)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable [LocalAssumptions D]
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
    (hc : GoodGrowth.CompactTopology (L.obj p.tail))
    (hr : Compared m u)

include a e hv hc hr in
set_option maxHeartbeats 2400000 in
theorem NativeFiltration.residual (hn : (L.obj p).sig.kind = .Cstar)
    (g : HasPrefix m) : NativeFiltration m u g := by
  intro j
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have hx := g.choose_spec.series
  have r := hx.theorem_10_9.1
  have he := GoodDirections.exponentials _ a hv
  obtain ⟨b,hb⟩ := GoodGrowth.sobolev hx he hc
  have ha := preceding (L.labels p) (L.labels p.tail) hd a e r
  obtain ⟨hu,hw⟩ := from_result (L.labels p) (L.labels p.tail) a hd e r
  exact Generation.natural (Z := m.Z) (nativeFactors m u) Q.setup Q.member a ha r b hb he
    (GoodGrowth.series hx) (margins _ _ _ m.Z.family (L.predecessor p.tail)).2
    hu hw (hr.standard m u) hn j.prop (sectionAt_spec m u g.choose_spec j)

include a e hv hc hr in
theorem NativeFiltration.all (g : HasPrefix m) : NativeFiltration m u g := by
  by_cases hn : (L.obj p).sig.kind = .Cstar
  · exact residual m u a e hv hc hr hn g
  exact direct m u a e hv hc hr hn g

end BMSZ.Theory.GoodIntegral
