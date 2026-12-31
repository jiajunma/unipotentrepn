import CombUnipotent.Theory.GoodIntegralFixedCells

/-! # The native chart and its registered decomposition on the same history -/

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

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

theorem Compared.fixed_sections (g : FixedCells m u)
    (a : Once m (nativeFactors m u)) (z : Covers L) :
    ∃ Q : m.Z.family.SiegelFactors, m.Sections Q .fixed :=
  ⟨nativeFactors m u,
    a.sections m (nativeFactors m u) z (FixedCells.charts m (nativeFactors m u) g)⟩

/-- The same tensor model is used for the comparison at all natural
characters, including both determinant choices. -/
def Compared.fixed_chart (g : FixedCells m u)
    (a : Once m (nativeFactors m u)) (z : Covers L) :
    GoodParabolic.Chart D W b c p hd .fixed where
  toBase := m
  comparison X hx :=
    (nativeFactors m u).parabolic m.Z (Compared.standard m u)
      (a.sections m (nativeFactors m u) z (FixedCells.charts m (nativeFactors m u) g) X hx)

end BMSZ.Theory.GoodIntegral
