import CombUnipotent.Theory.SiegelSeedExistence
import CombUnipotent.Theory.GoodIntegralSources
import CombUnipotent.Theory.GoodIntegralCompactComparison
import CombUnipotent.Theory.SiegelCharacterParameter

/-! # One registered comparison suffices for every model on the flag -/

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

theorem positive_dimension : 0 < m.R.sig.dim := by
  let z := p.program (L.labels p) (L.labels p.tail) hd
  exact SiegelCharacter.ambient_positive z.setup z.member m.Z.family
    (picked z)

/-- Both the metaplectic character and the Fréchet spaces are constructed
before invoking the Rallis theorem. -/
def nativeFactors : m.Z.family.SiegelFactors :=
  Directional.factors u (positive_dimension m) (SiegelSeed.seed u)

theorem Sources.transfer {Q : m.Z.family.SiegelFactors} (e : flag Q = ⟨k,u⟩)
    (g : Sources m u) : Sources m Q.chart := by
  let f := fun x : Σ k,m.Z.family.Coordinates k ↦ Sources m x.2
  change f (flag Q)
  rw [e]
  exact g

/-- Realize the canonical factors on this same flag. -/
theorem Sources.on_flag (g : Sources m u) :
    ∃ Q : m.Z.family.SiegelFactors, Realizations m Q :=
  ⟨nativeFactors m u,realizations m (nativeFactors m u) g⟩

theorem Compared.standard : (nativeFactors m u).Decomposition :=
  m.rallis (nativeFactors m u)

/-- The derivative graph spaces admit the native comparison directly. -/
def Compared.chart [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (g : Sources m u) :
    GoodParabolic.Chart D W b c p hd where
  toBase := m
  comparison X hx :=
    (nativeFactors m u).parabolic m.Z (Compared.standard m u)
      (Sources.sections m (nativeFactors m u) g X hx)

end BMSZ.Theory.GoodIntegral
