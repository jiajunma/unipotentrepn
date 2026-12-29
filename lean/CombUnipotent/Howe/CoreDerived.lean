import CombUnipotent.Howe.CoreMotion
import CombUnipotent.Theory.MixedBoundClosed

/-! # Topological irreducibility removes powers of an invariant ideal -/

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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

open ClassicalSpace ClassicalSpace.PolarOrbit
variable {S : ClassicalGroup} (d : S.CoverData) {X : Action S.G}
  (hw : CasselmanWallach d (operators X))

theorem skewDiff_derived : Derived (operators X) (skewDiff d hw) := by
  apply top_unique
  intro u ht
  clear ht
  obtain ⟨u,rfl⟩ := matrix_onto d u
  have h := (action_compatible d hw).derived
  have hu := (SetLike.ext_iff.mp h u).mpr (by trivial)
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨c,hc⟩ := hu
    apply Algebra.subset_adjoin
    refine ⟨c,?_⟩
    rw [skewDiff_real]
    exact hc
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h k =>
    rw [map_add]
    exact Subalgebra.add_mem _ h k
  | mul x y _ _ h k =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ h k

variable {J : TwoSidedIdeal (complexUEA S)}
  (hs : ∀ g : S.space.isometryGroup, ∀ u ∈ J, AC.Isometry.twist g u ∈ J)

include hs

theorem skewDiff_fixes : Annihilator.Fixes (operators X) (skewDiff d hw) J := by
  intro g u hu
  refine ⟨_,hs (realIsometry S g)⁻¹ u hu,fun x ↦ ?_⟩
  rw [← skewDiff_conjugate,← AC.Isometry.twist_mul,mul_inv_cancel,AC.Isometry.twist_one]

theorem skewDiff_kills (hi : X.Simple)
    {m : ℕ} (h : MixedBound.Power J m (Annihilator.ideal (skewDiff d hw))) :
    J ≤ Annihilator.ideal (skewDiff d hw) := by
  have := hw.poly
  have := hw.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := hw.complete
  have := OpenCell.frechet_baire X.V
  exact MixedBound.nilpotent (skewDiff_derived d hw) hi.2 (skewDiff_fixes d hw hs) h

end BMSZ.Theory.Paper.Howe
