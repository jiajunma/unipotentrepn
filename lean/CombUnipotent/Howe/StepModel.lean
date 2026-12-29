import CombUnipotent.Howe.StepRange
import CombUnipotent.Analysis.ThetaChange
import CombUnipotent.Analysis.NativePrescribedDual

/-!
# A realization of the integral quotient on a given smooth action

The data consist of a smooth contragredient and the integral
of (6.8). There is no requirement on the output representation
or on the kernel of the projection from the full lift.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

structure IntegralModel {S A : ClassicalGroup} (Q : SchrödingerPair S A)
    (X : Action A.G) (m : Measure A.G) [m.IsHaarMeasure] where
  Y : Action A.G
  J : Pairing X.V Y.V
  paired : Contragredient Q.source (operators X) (operators Y) J
  r : Seminorm ℂ (CompletedTensor X.V (Model Q.dim))
  s : Seminorm ℂ (CompletedTensor Y.V (Model Q.dim))
  c : ℝ
  matrix : MatrixIntegral m (coefficients (operators X) J) (fun k ↦ Q.ω.coeff (1,k)) r s c

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

theorem dual :
    Contragredient Q.target ((Symplectic.target Q.ω).onQuotient D.matrix)
      ((Symplectic.target Q.ω).onRight D.matrix) (Pairing.reduce D.matrix.form) :=
  Q.integral_contragredient D.matrix D.paired

def left : Action S.G := by
  have := D.dual.left.poly
  have := D.dual.left.separated
  exact Germs.action ((Symplectic.target Q.ω).onQuotient D.matrix)

def right : Action S.G := by
  have := D.dual.right.poly
  have := D.dual.right.separated
  exact Germs.action ((Symplectic.target Q.ω).onRight D.matrix)

theorem smooth : CasselmanWallach Q.target (operators D.left) := D.dual.left

theorem pairing :
    Contragredient Q.target (operators D.left) (operators D.right)
      (show Pairing D.left.V D.right.V from Pairing.reduce D.matrix.form) := D.dual

theorem projects : Projects Q.ω D.matrix (operators X) := by
  have := A.native.inv m
  have : m.IsMulRightInvariant := by rw [← Measure.inv_eq_self m];infer_instance
  exact project_input Q.ω D.matrix

def projection : LiftSpace Q.ω (operators X) →L[ℂ] D.left.V := D.projects.choose

theorem projection_open : IsOpenMap D.projection := D.projects.choose_spec.2.1

theorem projection_onto : Function.Surjective D.projection :=
  D.projects.choose_spec.1.surjective

theorem projection_class (z : CompletedTensor X.V (Model Q.dim)) :
    D.projection ((differences Q.ω (operators X)).mkQ z) = D.matrix.form.ker.mkQ z :=
  D.projects.choose_spec.2.2.1 z

theorem projection_equivariant (g : S.G) (z : LiftSpace Q.ω (operators X)) :
    D.projection (full Q.ω (operators X) g z) = D.left.act g (D.projection z) :=
  D.projects.choose_spec.2.2.2 g z

theorem quotient [PolynormableSpace ℂ X.V] : (Q.fullObject (operators X)).Quotient D.left :=
  ⟨D.projection,D.projection_equivariant,D.projection_onto,D.projection_open⟩

end IntegralModel

end BMSZ.Howe.SmoothTower
