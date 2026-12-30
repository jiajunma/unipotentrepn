import CombUnipotent.Howe.ProjectionAxes
import CombUnipotent.Howe.ProjectionMotion

/-!
# Recovering the derivative on every real generator

Compare the lifted compact motion by its vacuum and matrix entries.
The real Cartan decomposition then reduces an arbitrary generator
to the two verified cases.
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
variable (hs : ClassicalCover s)
  (hp : ∀ k : S.native.K, s.rep (ClassicalLift.compactLift d.standard.line k) =
    (S.native.defining.data.rep k.val).val)
  (hc : PolynomialImage.RealMatrix s (ClassicalLift.compactLift d.standard.line))
include hs hp hc

omit [PolynormableSpace ℂ F] in
theorem compare_compact (Y : real S.space) (h : S.space.theta Y.val = Y.val) (x : X) :
    q (j (M.D ⟨Y.val,Y.prop.1⟩ x)) =
    WeakAction.operator d w (toTangent S Y) (q (j x)) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let a : S.space.k := ⟨_,S.space.mem_k.mpr ⟨Y.prop.1,h⟩⟩
  let c := fun z ↦ ClassicalLift.compactLift d.standard.line (compact_motion d Y h z)
  have hz : c 0 = 1 := by simp only [c,compact_motion_zero,map_one]
  have ht : Continuous (compact_motion d Y h) :=
    (GoodOscillator.direction d (toTangent S Y)).cont.subtype_mk _
  have hv : ContinuousAt (fun z ↦ s.vacuum (c z)) 0 := (hc.vacuum.comp ht).continuousAt
  let f := (L.comp q).toLinearMap.comp j
  have ha := along_real M hs a c hz hv (motion_projects d Y h hp hc.real) x f
  have he (t : ℝ) : f (M.K (c t) x) = L (π (motion d (toTangent S Y) t) (q (j x))) := by
    change L (q (j (M.K (ClassicalLift.compactLift d.standard.line (compact_motion d Y h t)) x))) = _
    rw [r.compact,e]
    rfl
  simp only [he] at ha
  exact ha.unique (WeakAction.along_test d w _ L
    (GoodOscillator.direction d (toTangent S Y)) (GoodOscillator.velocity d (toTangent S Y)))

theorem compare_generator (Y : real S.space) (x : X) :
    q (j (M.D ⟨Y.val,Y.prop.1⟩ x)) =
    WeakAction.operator d w (toTangent S Y) (q (j x)) := by
  obtain ⟨⟨a,b⟩,⟨ha,ra,hb,rb,h⟩,_⟩ := S.space.real_decomposition Y.prop.1 Y.prop.2
  let A : real S.space := ⟨a,(S.space.mem_k.mp ha).1,ra⟩
  let B : noncompact S.space := ⟨b,⟨hb.1,rb⟩,(S.space.mem_p.mp hb).2⟩
  have hd : (⟨Y.val,Y.prop.1⟩ : S.space.g) =
      ⟨A.val,A.prop.1⟩ + ⟨B.val,B.prop.1.1⟩ := Subtype.ext h.symm
  have ht : toTangent S Y = toTangent S A + part S B :=
    (congrArg (toTangent S) (show Y = A + (⟨b,hb.1,rb⟩ : real S.space)
      from Subtype.ext h.symm)).trans (map_add _ _ _)
  change _ = WeakAction.differential d w (toTangent S Y) _
  rw [hd,map_add,LinearMap.add_apply,map_add,map_add,ht,map_add]
  exact congrArg₂ (· + ·) (compare_compact d r w q e hs hp hc A (S.space.mem_k.mp ha).2 x)
    (compare_noncompact d r w q e B x)

end BMSZ.Theory.Paper.Howe
