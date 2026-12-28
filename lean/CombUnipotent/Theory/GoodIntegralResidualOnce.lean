import CombUnipotent.Theory.GoodIntegralFullOnce
import CombUnipotent.Theory.GoodIntegralResidualVector

/-! # One family comparison without support frames in any type -/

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

include hv hc in
set_option maxHeartbeats 1800000 in
theorem CharacterInputs.full (hr : Compared m u)
    (l : CharacterInputs m u a e) : Once m (nativeFactors m u) := by
  intro h
  obtain ⟨X,hx,ι,d,sv,eq,v⟩ := l h
  let P := nativeFactors m u
  refine ⟨X,hx,fun j ↦ ?_⟩
  obtain ⟨n,⟨w⟩⟩ := v (P.ψ j) (P.natural j)
  have ha := prior_reading (k := k) m a hx e
  refine FullBound.signed m.Z u ha D hx.series.theorem_10_9.1 d sv eq n w ?_
  by_cases hn : (L.obj p).sig.kind = .Cstar
  · exact Residual.vector m u a e hv hc hx.series hr hn (P.natural j) w (d.good n)
  exact FullBound.vector m u a e hv hc hx.series hr hn (P.natural j) w

end BMSZ.Theory.GoodIntegral
