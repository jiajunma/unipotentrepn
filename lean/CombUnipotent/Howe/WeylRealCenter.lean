import CombUnipotent.Howe.WeylChartEquiv
import CombUnipotent.Howe.CenterRows

/-!
# The full invariant center in every real presentation

Transfer invariance under all complex isometries through the
coordinate isomorphism. The center is defined before the oscillator
is chosen. Its image in every algebra of operators is computed by
ordinary transport of subalgebras.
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

def complexChart : B ≃ₐ[ℂ] complexUEA S := v.iso.trans (matrixEquiv _)

def realInvariants : Subalgebra ℂ B :=
  (fullInvariants S.space).comap (complexChart v).toAlgHom

theorem realInvariants_mem (u : B) :
    u ∈ realInvariants v ↔
      ∀ g : S.space.isometryGroup, AC.Isometry.twist g (complexChart v u) = complexChart v u :=
  Iff.rfl

theorem realInvariants_central {u : B} (hu : u ∈ realInvariants v) (w : B) :
    Commute u w := by
  apply (complexChart v).injective
  rw [map_mul,map_mul]
  exact full_central (show complexChart v u ∈ fullInvariants S.space from hu) _

theorem realInvariants_map :
    (realInvariants v).map (complexChart v).toAlgHom = fullInvariants S.space :=
  Subalgebra.map_comap_eq_self_of_surjective (f := (complexChart v).toAlgHom)
    (complexChart v).surjective _

variable {E : Type} [Ring E] [Algebra ℂ E]
  (F : complexUEA S →ₐ[ℂ] E)

theorem realInvariants_image :
    (realInvariants v).map (F.comp (complexChart v).toAlgHom) =
      (fullInvariants S.space).map F := by
  rw [← Subalgebra.map_map,realInvariants_map]

theorem complexChart_range :
    (F.comp (complexChart v).toAlgHom).range = F.range := by
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨y,rfl⟩ := (complexChart v).surjective w
    exact ⟨y,rfl⟩

end BMSZ.Theory.Paper.Howe
