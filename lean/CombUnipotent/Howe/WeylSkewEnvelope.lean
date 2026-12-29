import CombUnipotent.Howe.WeylSkewAxes

/-!
# Real generators determine the action of the scalar-extended algebra

Combine the two parts of every real skew matrix. Extend by algebra
generation on the given real presentation. No density statement
for either the Lie algebra or the enveloping algebra is required.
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

variable (d : S.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
  (Q : complexUEA S →ₐ[ℂ] Module.End ℂ E)
  (D : Differential (S.native.paths d.finite) π)
  (hD : ∀ b, skewImage (S := S) Q ⟨(traceDirection S.space b).val,
    (traceDirection S.space b).prop.1⟩ = D.act b)
  (hK : ∀ (Y : real S.space), S.space.theta Y.val = Y.val → ∀ x,
    skewImage (S := S) Q ⟨Y.val,Y.prop.1⟩ x = WeakAction.operator d w (toTangent S Y) x)

include hD hK

theorem skew_real (Y : real S.space) (x : E) :
    skewImage (S := S) Q ⟨Y.val,Y.prop.1⟩ x =
    WeakAction.operator d w (toTangent S Y) x := by
  obtain ⟨⟨a,b⟩,⟨ha,ra,hb,rb,h⟩,_⟩ := S.space.real_decomposition Y.prop.1 Y.prop.2
  let A : real S.space := ⟨a,(S.space.mem_k.mp ha).1,ra⟩
  let B : noncompact S.space := ⟨b,⟨hb.1,rb⟩,(S.space.mem_p.mp hb).2⟩
  have hd : (⟨Y.val,Y.prop.1⟩ : matrixLie S.space) =
      ⟨A.val,A.prop.1⟩ + ⟨B.val,B.prop.1.1⟩ := Subtype.ext h.symm
  have ht : toTangent S Y = toTangent S A + part S B :=
    (congrArg (toTangent S) (show Y = A + (⟨b,hb.1,rb⟩ : real S.space)
      from Subtype.ext h.symm)).trans (map_add _ _ _)
  change _ = WeakAction.differential d w (toTangent S Y) _
  rw [hd,map_add,LinearMap.add_apply,ht,map_add]
  exact congrArg₂ (· + ·) (hK A (S.space.mem_k.mp ha).2 x) (skew_noncompact d w Q D hD B x)

theorem skew_envelope : Q.comp (toMatrix d) = WeakAction.enveloping d w := by
  apply AlgHom.ext
  intro u
  have h : u ∈ Algebra.adjoin ℂ (Set.range (generators d).i) := by
    rw [(generators d).span]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨Y,rfl⟩ := hu
    rw [AlgHom.comp_apply,toMatrix_axis]
    change _ = extend (WeakAction.lie d w) (inclusion _ (tangentMatrix d Y))
    rw [extend_inclusion]
    exact LinearMap.ext (skew_real d w Q D hD hK Y)
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]
  | add u v _ _ h k => rw [map_add,map_add,h,k]
  | mul u v _ _ h k => rw [map_mul,map_mul,h,k]

end BMSZ.Theory.Paper.Howe
