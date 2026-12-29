import CombUnipotent.Howe.FiniteCovariance
import CombUnipotent.Howe.CompactLinearTest

/-!
# Derivatives of lifted real compact motions

Even a discontinuous algebraic functional on all compact-finite vectors
can be evaluated by a continuous test on one compact orbit span together
with the infinitesimal vector.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.Polar.Lie Analysis.RootDensity
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock.Schrodinger Analysis.StarExact.Decay
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open Theory.GoodOscillator Theory.GoodIntegral.Generation
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)}
  (d : S.CoverData) (w : WeakAction (S := S) π)

open Cycle.Stabilizer.SquareRoot PolynomialImage

variable (h : SmoothModerate S π) (b : real S.space) (hb : S.space.theta b.val = b.val)

def compactMotion (hb : S.space.theta b.val = b.val) (t : ℝ) : S.native.K :=
  ⟨motion d (toTangent S b) t,in_compact d b hb t⟩

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem compactMotion_direction : Analysis.OpenCell.Compact.Direction (compactMotion d b hb) := by
  have e := direction d (toTangent S b)
  exact ⟨e.cont.subtype_mk _,Subtype.ext e.zero,fun t u ↦ Subtype.ext (e.add t u)⟩

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem compactMotion_entry (n : ℤ) (u : Coordinate S.V) :
    HasDerivAt (fun t ↦ u ((cover S.space S.sig.kind n).rep
      (ClassicalLift.compactLift d.standard.line (compactMotion d b hb t))).toLinearMap)
      (u b.val) 0 := by
  let B := ((u.restrictScalars ℝ).comp
    (matrices S.space).symm.toLinearMap).toContinuousLinearMap
  have he (x) : B (matrices S.space x) = u x := by
    change u ((matrices S.space).symm (matrices S.space x)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hd := B.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (Theory.GoodOscillator.velocity d (toTangent S b))
  change HasDerivAt (fun t ↦ B (matrices S.space ((cover S.space S.sig.kind n).rep
      (ClassicalLift.compactLift d.standard.line (compactMotion d b hb t))).toLinearMap))
      (B (matrices S.space b.val)) 0 at hd
  simpa only [he] using hd

theorem compactMotion_velocity (x : FinitePart S π) (l : Module.Dual ℂ (FinitePart S π)) :
    HasDerivAt (fun t ↦ l (finiteCompact S π (compactMotion d b hb t) x))
      (l (finiteAction d w h (realInclusion S.space b) x)) 0 := by
  obtain ⟨L,hL⟩ := l.exists_extend (p := FinitePart S π)
  let U := orbit (action S.native.K.subtype π) x.val
  let y := finiteAction d w h (realInclusion S.space b) x
  let T := U ⊔ Submodule.span ℂ {y.val}
  have : FiniteDimensional ℂ U := x.prop
  have : FiniteDimensional ℂ T := by unfold T; infer_instance
  obtain ⟨P,hP⟩ := continuous_test T L
  have he (k : S.native.K) : P (π k.val x.val) = l (finiteCompact S π k x) :=
    (hP _ (Submodule.mem_sup_left (mem_orbit (action S.native.K.subtype π) k x.val))).trans
      (DFunLike.congr_fun hL (finiteCompact S π k x))
  have hy : P (Theta.derived d w b x.val) = l y := by
    have hh := (hP _ (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton y.val)))).trans (DFunLike.congr_fun hL y)
    rw [show y.val = Theta.derived d w b x.val by
      unfold y
      rw [finiteAction_apply,infinitesimal_real]] at hh
    exact hh
  have hd := WeakAction.operator_test d w (toTangent S b) x.val P
  change HasDerivAt (fun t ↦ P (π (compactMotion d b hb t).val x.val))
    (P (Theta.derived d w b x.val)) 0 at hd
  simpa only [he,hy] using hd

end BMSZ.AC
