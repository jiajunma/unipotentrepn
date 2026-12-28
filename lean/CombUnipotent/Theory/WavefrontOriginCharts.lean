import CombUnipotent.Theory.WavefrontOriginRows

/-! # Extracting the scalar models from a single family of actual charts -/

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

variable (h : (L.obj p.tail).sig.dim ≤ 1)
  {X : Smooth (L.obj p.tail)} (hx : Series p.tail X)

include hx

theorem AnalyticRows.scalar (a : AnalyticRows m P) (j : ClassicalGroup.Family.Characters (L.obj p).sig.kind) :
    ∃ L₀ Y, Analytic m.Z X P.chart (P.ψ j) L₀ Y ∧
      Nonempty (VectorSection P.chart (P.ψ j) (origin (m.Z.phase P.k).source h).τ
        (twisted Y (originSign (L.obj p.tail)))) := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  obtain ⟨L₀,Y,z⟩ := a X hx j
  obtain ⟨v⟩ := z.vector Q.setup Q.member hx.theorem_10_9.1 (GoodGrowth.series hx) (P.natural j)
  exact ⟨L₀,Y,z,scalar_model (m.Z.phase P.k).source h hx v⟩

include h in
theorem realizations_of_one (r : ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y)
    (a : AnalyticRows m P) : Realizations m P := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  refine realizations_of_origin m P h hx ?_ a
  intro j
  obtain ⟨L₀,Y,z⟩ := r j
  obtain ⟨p,hp⟩ := pair z
  have hX := hx.theorem_10_9.1
  obtain ⟨v⟩ := (analytic z).vector Q.setup Q.member hX (GoodGrowth.series hx) (P.natural j)
  exact (Representative.of_model hX p hp v).sign

end BMSZ.Theory.WavefrontRow
