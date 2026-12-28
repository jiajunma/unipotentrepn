import CombUnipotent.Theory.WavefrontVectorRegistered

/-! # Registration of the small induced actions independently of analytic choices -/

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

def AnalyticRows : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    ∀ j, ∃ L₀ Y, Analytic m.Z X P.chart (P.ψ j) L₀ Y

def Representatives : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    ∀ j, Representative m.Z P.chart D X (P.ψ j)

theorem Representatives.realizations (v : Representatives m P) (a : AnalyticRows m P) :
    Realizations m P := by
  intro X hX j
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  obtain ⟨L₀,Y,z⟩ := a X hX j
  obtain ⟨s⟩ := z.vector Q.setup Q.member hX.theorem_10_9.1 (GoodGrowth.series hX) (P.natural j)
  exact ⟨L₀,Y,z,(v X hX j).represented s⟩

end BMSZ.Theory.WavefrontRow
