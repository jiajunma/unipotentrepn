import CombUnipotent.Theory.GoodIntegralProductSections
import CombUnipotent.Theory.GoodOscillatorSections

/-! # From matrix multiplication charts to all integrals in the oscillator catalog -/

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

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
open GoodOscillator

section Row

def ProductGeometry (m : GoodOscillator.Row W b p hd) (P : m.Z.family.SiegelFactors) : Prop :=
  Nonempty (Directional.Multiplication P.chart.frame.native.large m.R.native.K.subtype) ∧
    ∀ X : Smooth (L.obj p.tail), Series p.tail X → Directional.Geometries m.Z P X

end Row

section Catalog
open GoodCoinvariant GoodParameter
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (B : Catalog D M)
  (r : M.Registered) (u : LieModels B)

/-- No regularity test on any induced representation occurs in this input. -/
structure ProductData : Prop where
  groups : Groups B
  stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (B.stages.obj p).sig.dim),
    ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
      (_ : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (P : m.Z.family.SiegelFactors),
      ProductGeometry m P

namespace ProductData
variable {B r u} (v : ProductData B r u)
include v

omit hCharacterAction hPrimitive hSmoothVectors in
theorem siegel : GoodSiegel.Data B r := by
  refine ⟨v.groups,u.velocities,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := v.charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨q,P,fun X r ↦ ProductSections.sections q P g X r.series⟩

theorem geometric : GoodOscillator.Geometric B r u := by
  refine ⟨v.groups,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := v.charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨m,h,P,ProductSections.localSections q P g
    (v.siegel.parabolic.registered.plan.series p.tail)⟩

theorem integrals :
    v.siegel.Integrals v.siegel.parabolic.registered.plan :=
  v.siegel.integrals

end ProductData
end Catalog

end BMSZ.Theory.GoodIntegral
