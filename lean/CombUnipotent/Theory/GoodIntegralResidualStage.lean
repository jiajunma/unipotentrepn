import CombUnipotent.Theory.GoodIntegralResidualSmall
import CombUnipotent.Theory.GoodIntegralFullStage

/-! # The residual estimate on the actual preceding series -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Directional WavefrontRow FullBound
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

variable [LocalAssumptions D] {X : Smooth (L.obj p.tail)}
  {ψ : u.frame.native.large →* ℂ} {Y : ClassicalGroup.Sections m.U}

set_option maxHeartbeats 2400000 in
theorem stage (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
    (hc : GoodGrowth.CompactTopology (L.obj p.tail)) (hx : Series p.tail X)
    (hr : Compared m u) (hn : (L.obj p).sig.kind = .Cstar)
    (hψ : u.frame.native.Natural ψ) (g : SmallSections m.Z X u ψ Y)
    {G : Moment.Layers m.U.V Y.X}
    (hG : Moment.Layers.Good (m.U.native.paths (m.Z.phase (picked (p.program (L.labels p)
      (L.labels p.tail) hd))).target.finite) m.U.native.K.subtype Y.τ G) :
    let Q := p.program (L.labels p) (L.labels p.tail) hd
    let S := L.obj p.tail
    FullBound.Controlled (m.Z.phase (picked Q)).target
      (doubledOrbit (L.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have r := hx.theorem_10_9.1
  have he := GoodDirections.exponentials _ a hv
  obtain ⟨b,hb⟩ := GoodGrowth.sobolev hx he hc
  have ha := preceding (L.labels p) (L.labels p.tail) hd a e r
  obtain ⟨hu,hw⟩ := from_result (L.labels p) (L.labels p.tail) a hd e r
  exact natural (Z := m.Z) (nativeFactors m u) Q.setup Q.member a ha r b hb he
    (GoodGrowth.series hx) (margins _ _ _ m.Z.family (L.predecessor p.tail)).2
    hu hw (hr.standard m u) hn hψ g hG

end BMSZ.Theory.GoodIntegral.Residual
