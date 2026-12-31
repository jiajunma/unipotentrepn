import CombUnipotent.Theory.GoodIntegralPlaneCharts
import CombUnipotent.Theory.GoodIntegralProductData

/-! # Automatic multiplication charts in every row of the oscillator catalog -/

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

section Row

variable (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

/-- The remaining geometric input on a parabolic row. -/
def PlaneSections : Prop :=
  ∀ X : Smooth (L.obj p.tail), Series p.tail X → Directional.Geometries m.Z P X

theorem PlaneSections.product (g : PlaneSections m P) : ProductSections m P :=
  ⟨Directional.native_multiplication P.chart,g⟩

theorem PlaneSections.sections (g : PlaneSections m P) : m.Sections P :=
  fun X hX ↦ (g X hX).charts

theorem PlaneSections.localSections (g : PlaneSections m P)
    {X : Smooth (L.obj p.tail)} (hX : Series p.tail X) : LocalSections m P :=
  ⟨(g X hX).parameterTests,g⟩

end Row

open GoodCoinvariant GoodParameter GoodOscillator
attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (B : Catalog D M)
  (r : M.Registered) (u : LieModels B)

/-- The local multiplication chart and the two tests on the principal
series have been removed from the catalog inputs. -/
structure PlaneData : Prop where
  groups : Groups B
  stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (B.stages.obj p).sig.dim),
    ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
      (_ : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (P : m.Z.family.SiegelFactors),
      ∀ X : Smooth (B.stages.obj p.tail), Series p.tail X → Directional.Geometries m.Z P X

namespace PlaneData
variable {B r u} (v : PlaneData B r u)
include v

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem product : ProductData B r u := by
  refine ⟨v.groups,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := v.charts p hd
  exact ⟨m,h,P,Directional.native_multiplication P.chart,g⟩

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem geometric : GoodOscillator.Geometric B r u := v.product.geometric

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem siegel : GoodSiegel.Data B r := v.product.siegel

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem integrals :
    v.siegel.Integrals v.siegel.parabolic.registered.plan :=
  v.siegel.integrals

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (k : Parameter) (w : B.Wall r k) :
    Paper.Row (GoodPrimitive.Data.scope B r) (B.Special r k)
      (Construction.count k.xs k.s k.z) :=
  v.siegel.row k w

end PlaneData

end BMSZ.Theory.GoodIntegral
