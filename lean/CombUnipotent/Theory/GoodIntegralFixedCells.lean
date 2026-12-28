import CombUnipotent.Theory.GoodIntegralOpenCells
import CombUnipotent.Theory.WavefrontHistorySections

/-! # The sections at a fixed source and their transfer between character lists -/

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

/-- Only the source histories of the prescribed tower are tested. -/
def FixedCells : Prop :=
  ∀ X : Smooth (L.obj p.tail), W.Earlier C L p.tail X →
    ∀ ψ, u.frame.native.Natural ψ → ∃ Y, SmallSections m.Z X u ψ Y

theorem OpenCells.fixed (g : OpenCells m u) : FixedCells m u :=
  fun X hx ↦ g X hx.series

theorem FixedCells.transfer {Q : m.Z.family.SiegelFactors} (e : flag Q = ⟨k,u⟩)
    (g : FixedCells m u) : FixedCells m Q.chart := by
  let f := fun x : Σ k,m.Z.family.Coordinates k ↦ FixedCells m x.2
  change f (flag Q)
  rw [e]
  exact g

theorem FixedCells.charts (g : FixedCells m P.chart) (X : Smooth (L.obj p.tail))
    (hx : W.Earlier C L p.tail X) : ChartsAt m P X := by
  intro j
  obtain ⟨Y,h⟩ := g X hx _ (P.natural j)
  exact ⟨P.series j,Y,h.geometry (P.natural j) (P.normalized j) _ ()⟩

theorem each_character {X : Smooth (L.obj p.tail)} (a : Agreement m P X)
    (ψ : P.chart.frame.native.large →* ℂ) (hψ : P.chart.frame.native.Natural ψ) :
    RepresentativeSign m.Z P.chart D X ψ := by
  obtain ⟨j,rfl,_⟩ := SiegelCharacter.complete P hψ
  exact a j

/-- A different order of the characters, or different realizations of them,
does not require any additional wavefront representative. -/
theorem transfer_once {Q : m.Z.family.SiegelFactors} (e : flag Q = ⟨k,u⟩)
    (a : Once m (nativeFactors m u)) : Once m Q := by
  intro h
  obtain ⟨X,hx,b⟩ := a h
  refine ⟨X,hx,?_⟩
  let f := fun x : Σ k,m.Z.family.Coordinates k ↦ ∀ ψ, x.2.frame.native.Natural ψ →
    RepresentativeSign m.Z x.2 D X ψ
  have v : f (flag Q) := by
    rw [e]
    exact each_character m (nativeFactors m u) b
  exact fun j ↦ v _ (Q.natural j)

end BMSZ.Theory.GoodIntegral
