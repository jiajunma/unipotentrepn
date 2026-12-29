import CombUnipotent.Orbit.ParabolicChangeSection

/-! # Lifting the classical group on the radical quotient to the real centralizer -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}
namespace Reduction.Splitting
variable [FiniteDimensional ℂ V] {R : Reduction C N} (u v : R.Splitting)

variable {e : KernelQuotient C N ≃ₗ[ℂ] KernelQuotient C N}

def diagonal (e : KernelQuotient C N ≃ₗ[ℂ] KernelQuotient C N) : Module.End ℂ V :=
  LinearMap.id - u.lift.comp u.adjoint + u.lift.comp (e.toLinearMap.comp u.adjoint)

theorem diagonal_apply (x : V) :
    u.diagonal e x = x - u.lift (u.adjoint x) + u.lift (e (u.adjoint x)) := rfl

theorem diagonal_form (he : Preserves R.space R.space e) (x y : V) :
    C.B (u.diagonal e x) (u.diagonal e y) = C.B x y := by
  simp only [diagonal_apply,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,u.form,
    he.form]
  rw [← u.pair x,← u.pair x,← u.pair_flip _ y,← u.pair_flip _ y]
  ring

theorem diagonal_real (he : Preserves R.space R.space e) :
    Intertwines C.J C.J (u.diagonal e) := by
  intro x
  rw [diagonal_apply,diagonal_apply,map_add,map_sub,u.real,u.real,he.real,u.real_adjoint]

theorem diagonal_central (hn : RealElement C N) (x : V) :
    N (u.diagonal e x) = u.diagonal e (N x) := by
  simp only [diagonal_apply,map_add,map_sub,mem_ker.mp (u.contained _),u.adjoint_kills hn,
    map_zero]

theorem lift_isometry (hn : RealElement C N) (he : Preserves R.space R.space e) :
    ∃ g, Conjugate C C N N g ∧ ∀ z, g (u.lift z) = v.lift (e z) := by
  obtain ⟨g,hg,hh⟩ := centralizer_of_map _ (u.diagonal_form he) (u.diagonal_real he)
    (u.diagonal_central hn)
  obtain ⟨f,hf,hf'⟩ := u.change_section v hn
  refine ⟨g.trans f,hg.trans hf,fun z ↦ ?_⟩
  rw [LinearEquiv.trans_apply,hh,diagonal_apply,section_pair,sub_self,zero_add,hf']

end Reduction.Splitting
end BMSZ.Orbit.Parabolic
