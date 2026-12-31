import CombUnipotent.Theory.GoodOscillatorChartDuflo
import CombUnipotent.Theory.GoodSiegelData

/-! # From group coordinates and actual doubled oscillators to the Siegel comparison -/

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

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (u : LieModels b)

/-- All representation-theoretic comparisons use the oscillator selected by
the doubled family. Its two enveloping actions are determined by the groups. -/
structure Data : Prop where
  groups : Groups b
  stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : Row (M.tensors r.stable) (b.coordinates r groups.pairs) p hd)
      (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (P : m.Z.family.SiegelFactors),
      let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
      q.Sections P .fixed

namespace Data
variable {b r u} (v : Data b r u)

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
include v in
theorem siegel : GoodSiegel.Data b r := by
  refine ⟨v.groups,u.velocities,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,hp⟩ := v.charts p hd
  exact ⟨m.base (u.model p) (u.model p.tail) (u.hc p.tail) h,P,hp⟩

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSmoothVectors in
theorem equivalent (u : LieModels b) : Data b r u ↔ GoodSiegel.Data b r := by
  refine ⟨fun v ↦ v.siegel,fun h ↦ ⟨h.groups,h.stages,?_⟩⟩
  intro xs x p hd
  obtain ⟨q,P,hq⟩ := h.charts p hd
  refine ⟨Row.ofBase q,Row.ofBase_scoped (u.model p) (u.model p.tail) (u.hc p.tail) q,?_⟩
  change ∃ P : ((Row.ofBase q).base (u.model p) (u.model p.tail) (u.hc p.tail)
      (Row.ofBase_scoped _ _ _ q)).Z.family.SiegelFactors, _
  rw [Row.recovered]
  exact ⟨P,hq⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
include v in
theorem row (k : Parameter) (w : b.Wall r k) : Paper.Row (GoodPrimitive.Data.scope b r)
    (b.Special r k) (Construction.count k.xs k.s k.z) :=
  v.siegel.row k w

end Data

end BMSZ.Theory.GoodOscillator
