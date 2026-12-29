import CombUnipotent.Howe.FiniteAction
import CombUnipotent.Howe.FiniteCompactExtension
import CombUnipotent.Howe.SheetCovariance

/-!
# Compact covariance on the actual cover

For a real lift, conjugation of a real matrix matches the native
adjoint action. First extend in the matrix direction and then in the
compact group. This keeps the lift of every disconnected component.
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

open Cycle.Stabilizer.SquareRoot

variable (h : SmoothModerate S π) {n : ℤ}

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem adjoint_lift (n : ℤ) (k : S.native.K) (a : real S.space) :
    compactAd (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line k)
      (realInclusion S.space a) =
      realInclusion S.space (adjointOp S.matrix (S.native.cover.proj k.val) a) := by
  let g := (cover S.space S.sig.kind n).rep (ClassicalLift.compactLift d.standard.line k)
  apply Subtype.ext
  change g.conj a.val = (adjointOp S.matrix (S.native.cover.proj k.val) a).val
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := g.surjective v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact (adjointOp_apply S.matrix (S.native.cover.proj k.val) a w).symm

theorem finiteAction_real_cov (n : ℤ) (k : S.native.K) (a : S.space.g) (x : FinitePart S π) :
    finiteCompact S π k (finiteAction d w h a x) =
      finiteAction d w h (compactAd (cover S.space S.sig.kind n)
        (ClassicalLift.compactLift d.standard.line k) a) (finiteCompact S π k x) := by
  have he (b : real S.space) :
      finiteCompact S π k (finiteAction d w h (realInclusion S.space b) x) =
        finiteAction d w h (compactAd (cover S.space S.sig.kind n)
          (ClassicalLift.compactLift d.standard.line k) (realInclusion S.space b))
          (finiteCompact S π k x) := by
    apply Subtype.ext
    rw [adjoint_lift,finiteCompact_apply,finiteAction_apply,finiteAction_apply,
      finiteCompact_apply,infinitesimal_real,infinitesimal_real]
    exact (DFunLike.congr_fun (Theta.derived_conjugate d w k.val b) x.val).symm
  obtain ⟨b,c,rfl⟩ := real_split a
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,he]

theorem finiteAction_cov {r : ClassicalLift.Points S →* Module.End ℂ (FinitePart S π)}
    (hs : Sheet (cover S.space S.sig.kind n)) (hr : Rational (cover S.space S.sig.kind n) r)
    (hk : ∀ k, r (ClassicalLift.compactLift d.standard.line k) = finiteCompact S π k)
    (g : ClassicalLift.Points S) (a : S.space.g) (x : FinitePart S π) :
    r g (finiteAction d w h a x) =
      finiteAction d w h (compactAd (cover S.space S.sig.kind n) g a) (r g x) := by
  refine hr.covariance hs (finiteAction d w h) ?_ g a x
  intro t b y
  obtain ⟨k,e⟩ := lift_onto d n t
  rw [← e,hk]
  exact finiteAction_real_cov d w h n k b y

end BMSZ.AC
