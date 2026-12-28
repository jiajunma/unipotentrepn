import CombUnipotent.Theory.GoodIntegralCharacterFamily

/-! # Existence and support on each chosen direct summand -/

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
theorem NativeFiltration.direct (hn : (L.obj p).sig.kind ≠ .Cstar)
    (g : HasPrefix m) : NativeFiltration m u g := by
  intro j
  obtain ⟨M,hM,_⟩ := FullBound.stage m u a e hv hc g.choose_spec.series hr hn
    j.prop (sectionAt_spec m u g.choose_spec j)
  exact ⟨M,hM⟩

include a e hv hc hr in
set_option maxHeartbeats 2400000 in
/-- Good filtrations on the chosen family give control on all
its members, including those of residual type. -/
theorem NativeFiltration.support (g : HasPrefix m)
    (f : NativeFiltration m u g)
    (j : {ψ // u.frame.native.Natural ψ}) :
    let Q := p.program (L.labels p) (L.labels p.tail) hd
    let S := L.obj p.tail
    let Y := ChosenAction m u g j
    FullBound.Controlled (m.Z.phase (picked Q)).target
      (doubledOrbit (L.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ := by
  by_cases hn : (L.obj p).sig.kind = .Cstar
  · exact Residual.stage m u a e hv hc g.choose_spec.series hr hn j.prop
      (sectionAt_spec m u g.choose_spec j) (f j).choose_spec
  exact FullBound.stage m u a e hv hc g.choose_spec.series hr hn j.prop
    (sectionAt_spec m u g.choose_spec j)

end BMSZ.Theory.GoodIntegral
