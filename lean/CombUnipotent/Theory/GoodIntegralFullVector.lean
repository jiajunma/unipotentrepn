import CombUnipotent.Theory.GoodIntegralFullMove
import CombUnipotent.Theory.GoodIntegralFixedComparison

/-! # The same support bound for arbitrary smooth vector realizations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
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

variable [LocalAssumptions D] {X : Smooth (L.obj p.tail)}
  {ψ : u.frame.native.large →* ℂ} {Y : ClassicalGroup.Sections m.U}

set_option maxHeartbeats 2400000 in
theorem vector (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
    (hc : GoodGrowth.CompactTopology (L.obj p.tail)) (hx : Series p.tail X)
    (hr : Compared m u) (hn : (L.obj p).sig.kind ≠ .Cstar)
    (hψ : u.frame.native.Natural ψ) (g : VectorSection u ψ X.π Y) :
    let Q := p.program (L.labels p) (L.labels p.tail) hd
    let S := L.obj p.tail
    Controlled (m.Z.phase (picked Q)).target
      (doubledOrbit (L.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  obtain ⟨V,v⟩ := open_cells m u X hx ψ hψ
  have hc' := stage m u a e hv hc hx hr hn hψ v
  let N := Directional.normalized u ψ hψ.continuous
  have f : Analytic m.Z X u ψ N.1 V := v.geometry hψ N.2 _ ()
  obtain ⟨w⟩ := f.vector Q.setup Q.member hx.theorem_10_9.1 (GoodGrowth.series hx) hψ
  obtain ⟨j,_,hj⟩ := w.identify g (ContinuousLinearEquiv.refl ℂ X.E) (fun _ _ ↦ rfl)
  exact Controlled.move (Y := V) hc' v.weak_action.orbit j.toContinuousLinearMap j.surjective hj

end BMSZ.Theory.GoodIntegral.FullBound
