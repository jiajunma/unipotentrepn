import CombUnipotent.Theory.GoodIntegralFixedPacket
import CombUnipotent.Theory.WavefrontHistoryFrame

/-! # A target registration on one analytic section per natural character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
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
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (g : OpenCells m u)

/-- This is a reading on the strict predecessor. The compact cover in
the new row and the one in the catalog are proofs of the same property. -/
theorem prior_reading {X : Smooth (L.obj p.tail)} (hx : Prefix W C L p.tail X)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail)) :
    (assignment (m.Z.phase k).source (DualPart.momentDescent
      (p.program (L.labels p) (L.labels p.tail) hd).orbit
      ((L.obj p.tail).signs.1+(L.obj p.tail).signs.2))).has X.π (L.obj p.tail).cycle :=
  preceding (L.labels p) (L.labels p.tail) hd a e hx.series.theorem_10_9.1

/-- At each natural character one may use any normalized section model
for which the classical target comparison is registered. -/
def RegisteredTargets : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X),
      ∀ ψ, u.frame.native.Natural ψ → ∃ Y, SmallSections m.Z X u ψ Y ∧
        TargetRegistration m.Z u (prior_reading (k := k) m a hx e) D Y.τ

/-- For one source on this tower use the section spaces whose existence
was already supplied by the analytic construction. -/
def OpenCells.Targets : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X),
      ∀ ψ (hψ : u.frame.native.Natural ψ), TargetRegistration m.Z u
        (prior_reading (k := k) m a hx e) D (g X hx.series ψ hψ).choose.τ

theorem OpenCells.registered_targets (t : g.Targets m u a e) : RegisteredTargets m u a e := by
  intro h
  obtain ⟨X,hx,f⟩ := t h
  exact ⟨X,hx,fun ψ hψ ↦ ⟨_,(g X hx.series ψ hψ).choose_spec,f ψ hψ⟩⟩

theorem RegisteredTargets.once (t : RegisteredTargets m u a e) :
    Once m (nativeFactors m u) := by
  intro h
  obtain ⟨X,hx,f⟩ := t h
  refine ⟨X,hx,fun j ↦ ?_⟩
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  let P := nativeFactors m u
  obtain ⟨Y,hY,hf⟩ := f _ (P.natural j)
  have z : Analytic m.Z X u (P.ψ j) (P.series j) Y :=
    hY.geometry (P.natural j) (P.normalized j) _ ()
  have r := hx.series.theorem_10_9.1
  obtain ⟨w⟩ := z.vector Q.setup Q.member r (GoodGrowth.series hx.series) (P.natural j)
  exact (TargetRegistration.representative m.Z u (prior_reading (k := k) m a hx e)
    r hf w).sign

end BMSZ.Theory.GoodIntegral
