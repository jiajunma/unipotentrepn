import CombUnipotent.Orbit.ParabolicCentralizerLift

/-! # Every centralizer element acts by a real isometry on the radical quotient -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}
namespace Reduction.Splitting
variable [FiniteDimensional ℂ V] {R : Reduction C N} (u v : R.Splitting)

variable {g : V ≃ₗ[ℂ] V}

theorem pair_kernel {x y : V} (hx : x ∈ ker N) (hy : y ∈ ker N) :
    R.space.B (u.adjoint x) (u.adjoint y) = C.B x y := by
  rw [u.restrict ⟨x,hx⟩,u.restrict ⟨y,hy⟩,R.form]

theorem descend (hg : Conjugate C C N N g) :
    ∃ e, Preserves R.space R.space e ∧ ∀ x ∈ ker N, e (u.adjoint x) = u.adjoint (g x) := by
  have hk (x : V) (hx : x ∈ ker N) : g x ∈ ker N := by
    rw [mem_ker,hg.act,mem_ker.mp hx,map_zero]
  let f := u.adjoint.comp (g.toLinearMap.comp u.lift)
  have hf (x y) : R.space.B (f x) (f y) = R.space.B x y :=
    (u.pair_kernel (hk _ (u.contained x)) (hk _ (u.contained y))).trans
      ((hg.form _ _).trans (u.form x y))
  have hi : Function.Injective f := ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦
    R.space.nondegenerate.1 x (fun y ↦ by rw [← hf,mem_ker.mp hx,map_zero,LinearMap.zero_apply])
  let e := LinearEquiv.ofInjectiveEndo f hi
  have hr : Intertwines C.J C.J g.toLinearMap := hg.real
  refine ⟨e,⟨rfl,rfl,hf,u.real_adjoint.comp (hr.comp u.real)⟩,fun x hx ↦ ?_⟩
  apply sub_eq_zero.mp
  apply R.space.nondegenerate.1
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  change R.space.B (f (u.adjoint x) - u.adjoint (g x)) (f z) = 0
  rw [map_sub,LinearMap.sub_apply,hf,u.pair]
  exact sub_eq_zero.mpr ((u.pair_kernel (hk _ hx) (hk _ (u.contained z))).trans (hg.form _ _)).symm

end Reduction.Splitting
end BMSZ.Orbit.Parabolic
