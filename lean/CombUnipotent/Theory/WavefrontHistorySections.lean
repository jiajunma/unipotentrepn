import CombUnipotent.Theory.WavefrontHistorySummand

/-! # One geometric comparison suffices for every actual prefix -/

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

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

/-- Here the analytic models only need to exist on the fixed tower.
There is just one wavefront comparison per row and character. -/
theorem Once.sections (q : Once m P) (u : Covers L)
    (charts : ∀ X, W.Earlier C L p.tail X → ChartsAt m P X) :
    m.Sections P .fixed := by
  intro X hx
  have h := q.at_prefix m P u (Prefix.of_earlier hx)
  exact ((charts X hx).geometries m P h hx.series).charts

omit hSchmidVilonen hWavefrontInduction in
theorem Once.full (h : SignedRepresentatives m P) : Once m P := by
  rintro ⟨X,hx⟩
  exact ⟨X,hx,h X hx.series⟩

end BMSZ.Theory.WavefrontRow
