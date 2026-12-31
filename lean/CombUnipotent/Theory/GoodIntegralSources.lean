import CombUnipotent.Theory.GoodIntegralSmallSections
import CombUnipotent.Theory.WavefrontChartModels

/-! # The open-cell input for a fixed flag and its natural characters -/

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

/-- Choose only small-group sections for each character of the fixed
parabolic. The wavefront representative need not use their realization. -/
def Sources : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    ∀ ψ, u.frame.native.Natural ψ → ∃ Y,
      SmallSections m.Z X u ψ Y ∧ Represented m.Z u D X.π Y.τ

theorem Sources.normalized (g : Sources m P.chart)
    {X : Smooth (L.obj p.tail)} (hX : Series p.tail X) (j) :
    ∃ Y, Analytic m.Z X P.chart (P.ψ j) (P.series j) Y ∧
      Represented m.Z P.chart D X.π Y.τ := by
  obtain ⟨Y,h,e⟩ := g X hX _ (P.natural j)
  exact ⟨Y,h.geometry (P.natural j) (P.normalized j) _ (),e⟩

theorem Sources.realizations (g : Sources m P.chart) : Realizations m P := by
  intro X hX j
  obtain ⟨Y,h,e⟩ := normalized m P g hX j
  exact ⟨P.series j,Y,h,e⟩

theorem Sources.sections [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (g : Sources m P.chart) : m.Sections P :=
  Realizations.sections m P (realizations m P g)

end BMSZ.Theory.GoodIntegral
