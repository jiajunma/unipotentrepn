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

/-- Only one occurrence of the chosen flag in the domain of the
Rallis theorem is needed. The character order and spaces may differ. -/
def Compared : Prop :=
  ∃ Q : m.Z.family.SiegelFactors, flag Q = ⟨k,u⟩ ∧ m.problem Q ∈ D.siegel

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

theorem Sources.registered (e : Compared m u) (g : Sources m u) :
    ∃ Q : m.Z.family.SiegelFactors, m.problem Q ∈ D.siegel ∧ Realizations m Q := by
  obtain ⟨Q,h,e⟩ := e
  exact ⟨Q,e,realizations m Q (transfer m u h g)⟩

variable [LocalAssumptions D]

theorem Compared.standard (e : Compared m u) : (nativeFactors m u).Decomposition := by
  obtain ⟨Q,h,he⟩ := e
  exact Directional.decomposition Q _ h (LocalAssumptions.decomposition (m.problem Q) he)

/-- The analytic comparison can itself use the canonical derivative
graph spaces, even if these have no separate registration. -/
def Compared.chart (e : Compared m u) (g : Sources m u) :
    GoodParabolic.Chart D W b c p hd where
  toBase := m
  comparison X hx :=
    (nativeFactors m u).parabolic m.Z (e.standard m u)
      (Sources.sections m (nativeFactors m u) g X hx)

end BMSZ.Theory.GoodIntegral
