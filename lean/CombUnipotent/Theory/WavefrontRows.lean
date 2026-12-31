import CombUnipotent.Theory.WavefrontGeometry
import CombUnipotent.Theory.GoodIntegralSectionRows

/-! # Every Siegel character on the same painted row -/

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

/-- The regularity test is common to the family. Only the section
geometry and its two filtered modules depend on the preceding action. -/
def Rows : Prop :=
  Directional.ParameterTests m.Z P ∧
    ∀ X : Smooth (L.obj p.tail), Series p.tail X →
      ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (e : Rows m P)

include e
theorem Rows.localSections : GoodIntegral.LocalSections m P := by
  refine ⟨e.1,fun X hX j ↦ ?_⟩
  obtain ⟨L₀,Y,z⟩ := e.2 X hX j
  exact ⟨L₀,Y,geometry (p.program (L.labels p) (L.labels p.tail) hd).setup z⟩

/-- For each inducing character, including the residual quaternionic
factor, read the induced orbit on the section space of the very same
chart. The theorem on series is applied only at the strict tail. -/
theorem Rows.ranks (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (ha : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (X : Smooth (L.obj p.tail)) (hX : Series p.tail X) (j : ClassicalGroup.Family.Characters (L.obj p).sig.kind) :
    let Q := p.program (L.labels p) (L.labels p.tail) hd
    let S := L.obj p.tail
    ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y ∧
      ClassicalGroup.Family.ParabolicChart m.Z X P.k P.chart (P.ψ j) L₀ Y ∧
      ranked (m.Z.phase (picked Q)).target
        (doubledOrbit (L.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ
        (InducedWeak (L.obj p).sig.kind Q.orbit S.signs S.cycle) := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have r := hX.theorem_10_9.1
  have hc := preceding (L.labels p) (L.labels p.tail) hd a ha r
  obtain ⟨L₀,Y,z⟩ := e.2 X hX j
  exact ⟨L₀,Y,z,(geometry Q.setup z).chart_of_tests (P.natural j) (e.1.scalar j),
    section_ranks Q.setup Q.member hc r z⟩

end BMSZ.Theory.WavefrontRow
