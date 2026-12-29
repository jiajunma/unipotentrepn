import CombUnipotent.Howe.WeylCompactTest
import CombUnipotent.Analysis.NativeAxes

/-!
# Recover each real noncompact direction in the Weyl calculation

Use a dual trace coordinate for each axis in the chosen real basis.
Uniqueness of each scalar derivative and the real linearity of the
differential then suffice.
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

open Analysis.Positive.ClassicalRoots.Native.Extension
variable (d : S.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
  (Q : complexUEA S →ₐ[ℂ] Module.End ℂ E)
  (D : Differential (S.native.paths d.finite) π)
  (hD : ∀ b, skewImage (S := S) Q ⟨(traceDirection S.space b).val,
    (traceDirection S.space b).prop.1⟩ = D.act b)

include hD in
omit [PolynormableSpace ℂ E] in
theorem skew_axis (i : Schrodinger.Index S.space) (x : E) :
    skewImage (S := S) Q ⟨(vectors S.space i).val,(vectors S.space i).prop.1⟩ x =
      WeakAction.operator d w (axis i) x := by
  obtain ⟨b,hb⟩ := coefficients_onto S.space (fun k ↦ if k = i then 1 else 0)
  have he : (⟨(traceDirection S.space b).val,(traceDirection S.space b).prop.1⟩ :
      matrixLie S.space) = ⟨(vectors S.space i).val,(vectors S.space i).prop.1⟩ := by
    apply Subtype.ext
    change (traceDirection S.space b).val = _
    rw [← coefficients_sum]
    simp [hb]
  have ha : D.act b = D.atLine i := by
    change ∑ k, coefficients S.space b k • D.atLine k = D.atLine i
    simp [hb]
  rw [← he,hD,ha]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  exact fun L ↦ (D.deriv i x L).unique ((derivative d w).deriv i x L)

include hD in
theorem skew_noncompact (Y : noncompact S.space) (x : E) :
    skewImage (S := S) Q ⟨Y.val,Y.prop.1.1⟩ x =
    WeakAction.operator d w (part S Y) x := by
  let L : noncompact S.space →ₗ[ℝ] matrixLie S.space :=
    { toFun y := ⟨y.val,y.prop.1.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let R := (WeakAction.differential d w).comp (part S)
  let B : noncompact S.space →ₗ[ℝ] E :=
    { toFun y := R y x
      map_add' y z := by rw [map_add]; rfl
      map_smul' c y := by rw [map_smul]; rfl }
  suffices h : skewImage (S := S) Q (L Y) x = B Y from h
  rw [← (realBasis S.space).sum_repr Y,map_sum,map_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,LinearMap.map_smul_of_tower,LinearMap.smul_apply,map_smul,
    realBasis,Module.Basis.mk_apply]
  exact congrArg _ (skew_axis d w Q D hD i x)

end BMSZ.Theory.Paper.Howe
