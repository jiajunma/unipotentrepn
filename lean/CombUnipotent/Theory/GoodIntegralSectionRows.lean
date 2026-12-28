import CombUnipotent.Theory.GoodIntegralSectionFamily
import CombUnipotent.Theory.GoodSiegelData

/-! # Composing the geometric rows with the registered Siegel problem -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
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

def LocalSections : Prop :=
  Directional.ParameterTests m.Z P ∧
    ∀ X : Smooth (L.obj p.tail), Series p.tail X → Directional.Geometries m.Z P X

theorem LocalSections.sections (h : LocalSections m P) : m.Sections P :=
  fun X hX ↦ h.1.charts (h.2 X hX)

theorem LocalSections.chart [LocalAssumptions D] (e : m.problem P ∈ D.siegel)
    (h : LocalSections m P) :
    Nonempty (GoodParabolic.Chart D W b c p hd) :=
  ⟨m.chart P e (h.sections m P)⟩

end BMSZ.Theory.GoodIntegral
