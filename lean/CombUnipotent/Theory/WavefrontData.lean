import CombUnipotent.Theory.WavefrontRows
import CombUnipotent.Theory.GoodIntegralSectionData

/-! # From the two registered comparison theorems to the full Siegel row -/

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

open GoodCoinvariant GoodParameter

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered)

/-- Keep the local geometry and register its actual filtered pair at
each character. No open multiplicity, formula for the induced cycle or
inclusion of associated varieties is a separate field. -/
structure Data : Prop where
  groups : Groups b
  velocity : GoodDirections.Velocities b
  stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r groups.pairs)
      ((Catalog.category r groups.smooth).continuous_neg
        (Catalog.components r groups.smooth)) p hd)
      (P : m.Z.family.SiegelFactors), Rows m P

namespace Data
variable {b r} (d : Data b r)
include d

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem sections : GoodIntegral.SectionData b r := by
  refine ⟨d.groups,d.velocity,d.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,P,g⟩ := d.charts p hd
  exact ⟨m,P,Rows.localSections m P g⟩

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem siegel : GoodSiegel.Data b r := d.sections.siegel

theorem row (k : Parameter)
    (w : b.Wall r k) :
    Paper.Row (GoodPrimitive.Data.scope b r) (b.Special r k)
      (Construction.count k.xs k.s k.z) :=
  d.siegel.row k w

end Data

end BMSZ.Theory.WavefrontRow
