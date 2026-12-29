import CombUnipotent.Orbit.ParabolicReductionSection

/-! # The adjoint of any real section extends the quotient projection -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}
namespace Reduction.Splitting
variable [FiniteDimensional ℂ V] {R : Reduction C N} (u v : R.Splitting)

def adjoint : V →ₗ[ℂ] KernelQuotient C N :=
  (R.space.B.toDual R.space.nondegenerate).symm.toLinearMap.comp (u.lift.dualMap.comp C.B)

theorem pair (x : V) (y : KernelQuotient C N) :
    R.space.B (u.adjoint x) y = C.B x (u.lift y) :=
  LinearMap.congr_fun ((R.space.B.toDual R.space.nondegenerate).apply_symm_apply
    (u.lift.dualMap (C.B x))) y

theorem pair_flip (x : KernelQuotient C N) (y : V) :
    R.space.B x (u.adjoint y) = C.B (u.lift x) y := by
  rw [R.space.B_swap (u.adjoint y),u.pair,C.B_swap y,R.eps]

theorem real_adjoint : Intertwines C.J R.space.J u.adjoint := by
  intro x
  apply sub_eq_zero.mp
  apply R.space.nondegenerate.1
  intro z
  obtain ⟨y,rfl⟩ := R.space.J_surjective z
  rw [map_sub,LinearMap.sub_apply,R.space.B_J,u.pair,u.pair,← u.real,C.B_J,sub_self]

theorem restrict (x : ker N) : u.adjoint x = projectKernel C N x := by
  apply sub_eq_zero.mp
  apply R.space.nondegenerate.1
  intro z
  have h := R.form x ⟨u.lift z,u.contained z⟩
  rw [u.right] at h
  rw [map_sub,LinearMap.sub_apply,u.pair,h,sub_self]

theorem section_pair (x : KernelQuotient C N) : u.adjoint (v.lift x) = x :=
  (u.restrict ⟨v.lift x,v.contained x⟩).trans (v.right x)

theorem adjoint_kills (hn : RealElement C N) (x : V) : u.adjoint (N x) = 0 := by
  apply R.space.nondegenerate.1
  intro y
  have h := hn.skew x (u.lift y)
  rw [mem_ker.mp (u.contained y),map_zero,add_zero] at h
  rw [u.pair,h]

theorem image (hf : F ≤ ker N) : F.map u.adjoint = kernelImage C N F := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hf hx⟩,hx,(u.restrict _).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,u.restrict x⟩

end Reduction.Splitting
end BMSZ.Orbit.Parabolic
