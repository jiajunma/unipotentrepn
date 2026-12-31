import CombUnipotent.Theory.WavefrontAnalytic
import CombUnipotent.Theory.WavefrontSections
import CombUnipotent.Theory.WavefrontSectionReadings

/-! # Siegel comparisons with registration up to change of realization -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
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

/-- At every character, choose the analytic sections and a registered
representative of their pair of actions. The choice of good filtrations
and all cycle calculations are internal to that representative. -/
def Realizations : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    ∀ j, ∃ L₀ Y, Analytic m.Z X P.chart (P.ψ j) L₀ Y ∧ Represented m.Z P.chart D X.π Y.τ

theorem FilteredSections.realizations (h : FilteredSections m P) : Realizations m P := by
  intro X hX j
  obtain ⟨L₀,Y,z⟩ := h X hX j
  exact ⟨L₀,Y,analytic z,section_represented hX.theorem_10_9.1 z⟩

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (g : Realizations m P)

include g

theorem Realizations.plane : GoodIntegral.PlaneSections m P := by
  intro X hX j
  obtain ⟨L₀,Y,z,e⟩ := g X hX j
  exact ⟨L₀,Y,with_pair (p.program (L.labels p) (L.labels p.tail) hd).setup z e⟩

theorem Realizations.sections : m.Sections P :=
  (g.plane m P).sections m P

end BMSZ.Theory.WavefrontRow
