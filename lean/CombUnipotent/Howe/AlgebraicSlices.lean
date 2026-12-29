import CombUnipotent.Howe.RestrictedTensor
import CombUnipotent.Howe.AlgebraicCompact
import CombUnipotent.Howe.AlgebraicJoint

/-!
# A finite tensor for every joint coefficient

At a fixed polynomial take its entire compact orbit span. Every
functional on the target gives a map of this span to the restricted
bidual. All these maps land in one finite-dimensional piece of the
source, by finite compact multiplicities.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Analysis.SectionTen.HarishChandra

variable (Z : Model s t α β b) (M : HC s X) (hs : ClassicalCover s) (N : HC t Y)

theorem source_orbit (p : Pol ι) : FiniteDimensional ℂ (orbit Z.polynomialSource p) := by
  obtain ⟨f,hf,h⟩ := Z.actions.polynomial (LinearMap.ker_eq_bot.mpr Z.chart.injective) p
  obtain ⟨S,_,hs⟩ := HC.finite_values hf
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change a g p ∈ S
  rw [h]
  exact S.smul_mem _ (hs _)

def joint_test (f : Z.AlgebraicJoint (M.restrictedDual hs) N) (D : Dual ℂ Y) :
    Pol ι →ₗ[ℂ] (M.restrictedDual hs).restricted :=
  let F : Pol ι →ₗ[ℂ] Dual ℂ M.restricted :=
    (LinearMap.llcomp ℂ M.restricted Y ℂ D).comp f.val
  F.codRestrict _ fun p ↦ by
    let T := orbit Z.polynomialSource p
    have : FiniteDimensional ℂ T := Z.source_orbit p
    refine (M.restrictedDual hs).in_restricted (S := T.map F) fun g ↦ ?_
    refine ⟨_,mem_orbit _ g _,LinearMap.ext fun l ↦ ?_⟩
    exact congrArg D (f.laws.source g p l)

theorem joint_test_compact (f : Z.AlgebraicJoint (M.restrictedDual hs) N)
    (D : Dual ℂ Y) (g : G) (p : Pol ι) :
    Z.joint_test M hs N f D (a g p) =
      ((M.restrictedDual hs).restrictedDual hs).K g (Z.joint_test M hs N f D p) :=
  Subtype.ext (LinearMap.ext fun l ↦ congrArg D (f.laws.source g p l))

theorem joint_in_slice (hm : FiniteTypes M.K)
    (f : Z.AlgebraicJoint (M.restrictedDual hs) N) (p : Pol ι) :
    f.val p ∈ LinearMap.range M.slice := by
  let T := orbit Z.polynomialSource p
  have : FiniteDimensional ℂ T := Z.source_orbit p
  let τ := restrictAction Z.polynomialSource T (orbit_stable Z.polynomialSource p)
  obtain ⟨S,_,hS⟩ := hm τ
  apply M.in_slice hs (S := S)
  intro l hl
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro D
  let e := M.bidualEquiv hs hm
  let J := Z.joint_test M hs N f D
  let F := e.symm.toLinearMap.comp (J.comp T.subtype)
  have hi (g) (u : T) : F (τ g u) = M.K g (F u) := by
    change e.symm (J (a g u.val)) = M.K g (e.symm (J u.val))
    rw [show J (a g u.val) = _ from Z.joint_test_compact M hs N f D g u.val]
    exact (M.bidualEquiv_laws hs hm).inverse.compact g _
  have h : l.val (e.symm (J p)) = 0 := hl _ (hS F hi ⟨p,self_mem_orbit _ _⟩)
  have he := congrArg (fun z : (M.restrictedDual hs).restricted ↦ z.val l)
    (e.apply_symm_apply (J p))
  exact he.symm.trans h

end BMSZ.AC.Model
