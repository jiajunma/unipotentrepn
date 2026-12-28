import CombUnipotent.Theory.GoodIntegralCompared
import CombUnipotent.Theory.WavefrontVectorRows

/-! # Local sections and wavefront representatives can be chosen independently -/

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

/-- Only the smaller open-cell data, independent of any cycle calculation. -/
def OpenCells : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    ∀ ψ, u.frame.native.Natural ψ → ∃ Y, SmallSections m.Z X u ψ Y

theorem OpenCells.analytic (v : OpenCells m P.chart) : AnalyticRows m P := by
  intro X hX j
  obtain ⟨Y,h⟩ := v X hX _ (P.natural j)
  exact ⟨P.series j,Y,h.geometry (P.natural j) (P.normalized j) _ ()⟩

/-- The flag and character determine the vector sections up to
isomorphism. This permits a single representative for all the
small-side realizations for that character and that predecessor. -/
theorem OpenCells.sources (v : OpenCells m P.chart) (a : Representatives m P) :
    Sources m P.chart := by
  intro X hX ψ hψ
  obtain ⟨j,rfl,_⟩ := SiegelCharacter.complete P hψ
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  obtain ⟨Y,h⟩ := v X hX _ hψ
  have z : Analytic m.Z X P.chart (P.ψ j) (P.series j) Y :=
    h.geometry hψ (P.normalized j) _ ()
  obtain ⟨w⟩ := z.vector Q.setup Q.member hX.theorem_10_9.1 (GoodGrowth.series hX) hψ
  exact ⟨Y,h,(a X hX j).represented w⟩

theorem OpenCells.native (v : OpenCells m u) (a : Representatives m (nativeFactors m u)) :
    Sources m u := sources m (nativeFactors m u) v a

end BMSZ.Theory.GoodIntegral
