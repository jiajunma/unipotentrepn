import CombUnipotent.Howe.WeylTangent

/-!
# Identify full centers by their actual twists

Use the project's FullCenter on a real presentation. The test only
requires equality of the two fixed sets on central elements. It
therefore applies also to a smaller choice of diagram automorphisms
when that fixed set has been checked.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
open Orbit.MYD _root_.ACResult Orbit.Levi
open Counting.Continuation BMSZ.Theory.Annihilator
open BMSZ.Howe BMSZ.Howe.CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] GoodOscillator.separates
open CenterTransfer
variable {B B' : Type} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  (v : Realization S D) (v' : Realization A D')
variable {Z : Type} {C : Center S.sig Z B}

theorem realInvariants_twists (u : B) :
    u ∈ realInvariants v ↔ ∀ g, chartTwist v g u = u := by
  rw [realInvariants_mem]
  exact forall_congr' fun g ↦ ((complexChart v).symm_apply_eq).symm

theorem realInvariants_criterion (H : v.FullCenter C) :
    Set.range C.incl = (realInvariants v : Set B) ↔
      ∀ u : B, (∀ y, Commute u y) →
        ((∀ σ ∈ H.extra, σ u = u) ↔ ∀ g, chartTwist v g u = u) := by
  constructor
  · intro e u h
    rw [← realInvariants_twists]
    change _ ↔ u ∈ (realInvariants v : Set B)
    rw [← e,H.identifies,and_iff_right h]
  · intro e
    ext u
    rw [H.identifies]
    change _ ↔ u ∈ realInvariants v
    refine ⟨fun h ↦ (realInvariants_twists v u).mpr ((e u h.1).mp h.2),fun hu ↦ ?_⟩
    have hc := realInvariants_central v hu
    exact ⟨hc,(e u hc).mpr ((realInvariants_twists v u).mp hu)⟩

def chartFullCenter (e : Set.range C.incl = (realInvariants v : Set B)) : v.FullCenter C where
  extra := Set.range (chartTwist v)
  preserves := by
    rintro _ ⟨g,rfl⟩
    exact chartTwist_mem v g
  identifies u := by
    rw [e]
    change u ∈ realInvariants v ↔ _
    refine ⟨fun hu ↦ ⟨realInvariants_central v hu,?_⟩,fun h ↦
      (realInvariants_twists v u).mpr fun g ↦ h.2 _ (Set.mem_range_self g)⟩
    rintro _ ⟨g,rfl⟩
    exact (realInvariants_twists v u).mp hu g

end BMSZ.Theory.Paper.Howe
