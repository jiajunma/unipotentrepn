import CombUnipotent.Theory.WavefrontSections
import CombUnipotent.Theory.WavefrontClassification

/-! # The intrinsic oscillator row with its registered inducing sections -/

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

open GoodCoinvariant GoodParameter GoodOscillator

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (B : Catalog D M)
  (r : M.Registered) (u : LieModels B)

/-- The oscillator and its Lie action come from the real group data.
Only the fixed section geometry and the registered wavefront pair
are supplied for each inducing character. -/
structure Plane : Prop where
  groups : Groups B
  stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (B.stages.obj p).sig.dim),
    ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
      (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (P : m.Z.family.SiegelFactors),
      let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
      FilteredSections q P

namespace Plane
variable {B r u} (v : Plane B r u)

omit hCharacterAction hPrimitive hSmoothVectors in
include v in
theorem planeData : GoodIntegral.PlaneData B r u := by
  refine ⟨v.groups,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := v.charts p hd
  exact ⟨m,h,P,FilteredSections.plane _ _ g⟩

include v in
/-- Build the comparison pointwise first. The plan so obtained supplies
the strict predecessor used to recover the uniform parameter tests. -/
theorem registered : WavefrontRow.Data B r := by
  refine ⟨v.groups,u.velocities,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := v.charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨q,P,FilteredSections.rows q P g
    (v.planeData.siegel.parabolic.registered.plan.series p.tail)⟩

/-- With the group Lie models fixed, the old tests on scalar sections
add no hypothesis, even in the two quaternionic families. -/
theorem equivalent (u : LieModels B) : Plane B r u ↔ WavefrontRow.Data B r := by
  refine ⟨fun v ↦ v.registered,fun d ↦ ⟨d.groups,d.stages,?_⟩⟩
  intro xs x p hd
  obtain ⟨q,P,g⟩ := d.charts p hd
  refine ⟨Row.ofBase q,Row.ofBase_scoped (u.model p) (u.model p.tail) (u.hc p.tail) q,?_⟩
  change ∃ P : ((Row.ofBase q).base (u.model p) (u.model p.tail) (u.hc p.tail)
    (Row.ofBase_scoped _ _ _ q)).Z.family.SiegelFactors, _
  rw [Row.recovered]
  exact ⟨P,g.2⟩

end Plane

end BMSZ.Theory.WavefrontRow
