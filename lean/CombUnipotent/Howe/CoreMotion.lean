import CombUnipotent.Howe.CoreIntrinsic

/-! # The actual group motion on the complexified differential -/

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

def realIsometry (S : ClassicalGroup) : S.G →* S.space.isometryGroup where
  toFun g := ⟨(S.native.defining.data.rep g).val,(S.native.defining.data.rep g).prop.1⟩
  map_one' := by apply Subtype.ext; dsimp; rw [map_one]; rfl
  map_mul' g h := by apply Subtype.ext; dsimp; rw [map_mul]; rfl

theorem skew_motion (g : S.G) (Y : realLie d) :
    skewChart d (adjointMotion d g Y) = AC.Isometry.adjoint (realIsometry S g) (skewChart d Y) := by
  apply Subtype.ext
  change (matrices S.space).symm (S.native.represent g * Y.val * S.native.represent g⁻¹) = _
  have hv (k : S.G) : (matrices S.space).symm (S.native.represent k) =
      (realIsometry S k).val.toLinearMap :=
    (matrices S.space).symm_apply_apply _
  rw [map_mul,map_mul,hv,hv,map_inv]
  rfl

def skewDiff : complexUEA S →ₐ[ℂ] Module.End ℂ X.V :=
  (actionDiff d hw).comp (fromMatrix d)

theorem skewDiff_real (u : algebraAt d) :
    skewDiff d hw (toMatrix d u) = actionDiff d hw u := by
  rw [skewDiff,AlgHom.comp_apply,from_to_matrix]

theorem skewDiff_generator (Y : realLie d) (x : X.V) :
    skewDiff d hw (ι ℂ (skewChart d Y)) x =
      WeakAction.operator d hw.toSmoothModerate.weakAction Y x := by
  have := hw.poly
  have := Moment.separating (X := X.V)
  rw [skewDiff,AlgHom.comp_apply,fromMatrix_axis]
  change extend (WeakAction.lie d hw.toSmoothModerate.weakAction) (inclusion _ Y) x = _
  rw [extend_inclusion]
  rfl

theorem skewDiff_conjugate (g : S.G) (u : complexUEA S) (x : X.V) :
    skewDiff d hw (AC.Isometry.twist (realIsometry S g) u) (operators X g x) =
      operators X g (skewDiff d hw u x) := by
  have := hw.poly
  have := Moment.separating (X := X.V)
  obtain ⟨u,rfl⟩ := matrix_onto d u
  have h : u ∈ Algebra.adjoin ℂ (Set.range (inclusion (realLie d))) := by
    rw [generators_span]
    trivial
  induction h using Algebra.adjoin_induction generalizing x with
  | mem u hu =>
    obtain ⟨Y,rfl⟩ := hu
    rw [toMatrix_incl,AC.Isometry.twist_gen,← skew_motion,skewDiff_generator]
    erw [skewDiff_generator d hw (adjointMotion d g Y)]
    exact WeakAction.conjugate d hw.toSmoothModerate.weakAction g Y x
  | algebraMap c =>
    simp only [AlgHom.commutes,AlgEquiv.commutes,Module.algebraMap_end_apply,map_smul]
  | add u v _ _ h k =>
    simp only [map_add,LinearMap.add_apply,h,k]
  | mul u v _ _ h k =>
    simp only [map_mul,mul_apply_eq_comp,k,h]

end BMSZ.Theory.Paper.Howe
