import CombUnipotent.Theory.GoodIntegralSectionRows

/-! # Application to a fixed catalog with real Siegel data -/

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

open GoodCoinvariant GoodParameter

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered)

/-- Geometric input before verifying weak second derivatives of sections. -/
structure SectionData : Prop where
  groups : Groups b
  velocity : GoodDirections.Velocities b
  stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r groups.pairs)
      ((Catalog.category r groups.smooth).continuous_neg
        (Catalog.components r groups.smooth)) p hd)
      (P : m.Z.family.SiegelFactors), LocalSections m P

variable {b r} (h : SectionData b r)
include h

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem SectionData.siegel : GoodSiegel.Data b r := by
  refine ⟨h.groups,h.velocity,h.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,P,v⟩ := h.charts p hd
  exact ⟨m,P,fun X r ↦ v.sections m P X r.series⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem SectionData.row (k : Parameter)
    (w : b.Wall r k) :
    Paper.Row (GoodPrimitive.Data.scope b r) (b.Special r k)
      (Construction.count k.xs k.s k.z) :=
  h.siegel.row k w

end BMSZ.Theory.GoodIntegral
