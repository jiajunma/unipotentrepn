import CombUnipotent.Theory.GoodIntegralResidualStage
import CombUnipotent.Theory.GoodIntegralFullVector

/-! # Residual support on any good realization of the vector sections -/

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

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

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
    (hr : Compared m u) (hn : (L.obj p).sig.kind = .Cstar)
    (hψ : u.frame.native.Natural ψ) (g : VectorSection u ψ X.π Y)
    {G : Moment.Layers m.U.V Y.X}
    (hG : Moment.Layers.Good (m.U.native.paths (m.Z.phase (picked (p.program (L.labels p)
      (L.labels p.tail) hd))).target.finite) m.U.native.K.subtype Y.τ G) :
    let Q := p.program (L.labels p) (L.labels p.tail) hd
    let S := L.obj p.tail
    FullBound.Controlled (m.Z.phase (picked Q)).target
      (doubledOrbit (L.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  obtain ⟨V,v⟩ := open_cells m u X hx ψ hψ
  let N := Directional.normalized u ψ hψ.continuous
  have f : Analytic m.Z X u ψ N.1 V := v.geometry hψ N.2 _ ()
  obtain ⟨w⟩ := f.vector Q.setup Q.member hx.theorem_10_9.1 (GoodGrowth.series hx) hψ
  obtain ⟨j,_,hj⟩ := w.identify g (ContinuousLinearEquiv.refl ℂ X.E) (fun _ _ ↦ rfl)
  have hs (y) : Continuous fun g ↦ Y.τ g y := by
    obtain ⟨x,rfl⟩ := j.surjective y
    simp only [← hj]
    exact j.continuous.comp (v.weak_action.orbit x)
  have hh := Weak.compact_admits (A := m.U) hs
  have : SeparatingDual ℂ V.X := Moment.separating
  have : SeparatingDual ℂ Y.X := Moment.separating
  have he (g y) : j.symm.toContinuousLinearMap (Y.τ g y) =
      V.τ g (j.symm.toContinuousLinearMap y) := by
    apply j.injective
    simp [hj]
  obtain ⟨N,n,_⟩ := hG.image hh.strong hh.average j.symm.toContinuousLinearMap j.symm.surjective he
  have hc' := Residual.stage m u a e hv hc hx hr hn hψ v n
  exact FullBound.Controlled.move (Y := V) hc' v.weak_action.orbit j.toContinuousLinearMap j.surjective hj

end BMSZ.Theory.GoodIntegral.Residual
