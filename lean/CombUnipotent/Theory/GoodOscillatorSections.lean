import CombUnipotent.Theory.GoodOscillatorData
import CombUnipotent.Theory.GoodIntegralSectionData
import CombUnipotent.Theory.GoodSiegelUnitarity

/-! # Combining the computed Lie actions with the local geometry of principal sections -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

section Row
variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

def Row.Geometry (m : Row W b p hd) (P : m.Z.family.SiegelFactors) : Prop :=
  GoodIntegral.Directional.ParameterTests m.Z P ∧
    ∀ X : Smooth (L.obj p.tail), Series p.tail X → GoodIntegral.Directional.Geometries m.Z P X

theorem Row.localSections (m : Row W b p hd) (P : m.Z.family.SiegelFactors)
    (g : m.Geometry P) (v : ModelAt (L.obj p)) (w : ModelAt (L.obj p.tail))
    (hc : w.HarishChandra (L.obj p.tail).center) (h : m.Scoped v w hc D c) :
    GoodIntegral.LocalSections (m.base v w hc h) P := g

end Row

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (u : LieModels b)

/-- All local tests are stated on the doubled family itself. Only the
registration of the problem uses the resulting parabolic base. -/
structure Geometric : Prop where
  groups : Groups b
  stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : Row (M.tensors r.stable) (b.coordinates r groups.pairs) p hd)
      (_ : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (P : m.Z.family.SiegelFactors),
      m.Geometry P

namespace Geometric
variable {b r u} (v : Geometric b r u)
include v

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem sections : GoodIntegral.SectionData b r := by
  refine ⟨v.groups,u.velocities,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := v.charts p hd
  exact ⟨m.base (u.model p) (u.model p.tail) (u.hc p.tail) h,P,
    m.localSections P g _ _ _ h⟩

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem siegel : GoodSiegel.Data b r := v.sections.siegel

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem parabolic : Data b r u := (Data.equivalent u).mpr v.siegel

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (k : Parameter) (w : b.Wall r k) : Paper.Row (GoodPrimitive.Data.scope b r)
    (b.Special r k) (Construction.count k.xs k.s k.z) :=
  v.siegel.row k w

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem integrals :
    v.siegel.Integrals v.siegel.parabolic.registered.plan :=
  v.siegel.integrals

end Geometric

end BMSZ.Theory.GoodOscillator
