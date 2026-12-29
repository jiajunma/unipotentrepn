import CombUnipotent.Howe.ProjectionLower
import CombUnipotent.Howe.ProjectionMatrix
import CombUnipotent.Theory.GoodIntegralGeneratedCompact

/-!
# The noncompact axes of the matrix comparison

Choose a trace coordinate isolating each real basis axis. Compare
the weak derivatives after an arbitrary continuous equivariant map,
in particular the inclusion of the closed kernel.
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

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator Theory.GoodOscillator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} (d : S.CoverData)
open ClassicalSpace ClassicalSpace.PolarOrbit Theory.GoodIntegral.Generation
open Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {E F X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [PolynormableSpace ℂ F] [SeparatingDual ℂ F]
  {σ : S.G →* (E →L[ℂ] E)} {π : S.G →* (F →L[ℂ] F)}
  {s : Cover (ClassicalLift.Points S) S.space} {M : HC s X} {j : X →ₗ[ℂ] E}
  (r : RealizesFinite d σ M j)
  (w : WeakAction (S := S) π) (q : E →L[ℂ] F) (e : ∀ g x, q (σ g x) = π g (q x))

include r e

omit [PolynormableSpace ℂ F] in
theorem compare_axis (i : Fock.Schrodinger.Index S.space) (x : X) :
    q (j (M.D ⟨(vectors S.space i).val,(vectors S.space i).prop.1⟩ x)) =
    WeakAction.operator d w (axis i) (q (j x)) := by
  obtain ⟨D,hD⟩ := r.derivative
  obtain ⟨b,hb⟩ := coefficients_onto S.space (fun k ↦ if k = i then 1 else 0)
  have he : HC.direction S.space b = ⟨(vectors S.space i).val,(vectors S.space i).prop.1⟩ := by
    apply Subtype.ext
    change (Fock.traceDirection S.space b).val = _
    rw [← coefficients_sum]
    simp [hb]
  have ha : D.act b = D.atLine i := by
    change ∑ k, coefficients S.space b k • D.atLine k = D.atLine i
    simp [hb]
  rw [← he,hD,ha]
  exact D.intertwines q e (derivative d w) i (j x)

open Analysis.Positive.ClassicalRoots.Native.Extension

theorem compare_noncompact (Y : noncompact S.space) (x : X) :
    q (j (M.D ⟨Y.val,Y.prop.1.1⟩ x)) =
    WeakAction.operator d w (part S Y) (q (j x)) := by
  let A : noncompact S.space →ₗ[ℝ] S.space.g :=
    { toFun y := ⟨y.val,y.prop.1.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let R := (WeakAction.differential d w).comp (part S)
  let B : noncompact S.space →ₗ[ℝ] F :=
    { toFun y := R y (q (j x))
      map_add' y z := by rw [map_add]; rfl
      map_smul' c y := by rw [map_smul]; rfl }
  suffices h : q (j (M.D (A Y) x)) = B Y from h
  rw [← (realBasis S.space).sum_repr Y,map_sum,map_sum,map_sum,LinearMap.sum_apply,
    map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,LinearMap.map_smul_of_tower,LinearMap.smul_apply,LinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower,map_smul,
    realBasis,Module.Basis.mk_apply]
  exact congrArg _ (compare_axis d r w q e i x)

end BMSZ.Theory.Paper.Howe
