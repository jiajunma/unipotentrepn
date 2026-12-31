import CombUnipotent.Theory.WavefrontRows
import CombUnipotent.Theory.GoodIntegralPlaneData

/-! # Removing scalar parameter tests from the registered cycle rows -/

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

/-- On the actual section chart retain the registered geometric pair
and the local translations. No infinitesimal test on the principal
series or its reciprocal is specified. -/
def FilteredSections : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (g : FilteredSections m P)
include g

theorem FilteredSections.plane : GoodIntegral.PlaneSections m P := by
  intro X hX j
  obtain ⟨L₀,Y,z⟩ := g X hX j
  exact ⟨L₀,Y,geometry (p.program (L.labels p) (L.labels p.tail) hd).setup z⟩

/-- Apply the native multiplication chart at each actual predecessor.
This construction does not require the existence of a series on the
current row, or even the advance choice of a source representation. -/
theorem FilteredSections.sections : m.Sections P :=
  fun X hX ↦ (g.plane m P X hX).charts

theorem FilteredSections.rows {X : Smooth (L.obj p.tail)} (hX : Series p.tail X) :
    Rows m P :=
  ⟨(g.plane m P X hX).parameterTests,g⟩

end BMSZ.Theory.WavefrontRow
