import CombUnipotent.Orbit.ParabolicTruncatedExp

/-!
# Moving between real sections by an isometry centralizing N

For two sections u and v, the skew operator v u* − u v* has cube
zero. Its exponential acts as the identity on the quotient and takes
the first section to the second, including on degenerate subspaces.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}
namespace Reduction.Splitting
variable [FiniteDimensional ℂ V] {R : Reduction C N} (u v : R.Splitting)

def difference : Module.End ℂ V := (v.lift.comp u.adjoint) - (u.lift.comp v.adjoint)

theorem difference_apply (x : V) :
    u.difference v x = v.lift (u.adjoint x) - u.lift (v.adjoint x) := rfl

theorem difference_real : RealElement C (u.difference v) := by
  constructor
  · intro x y
    rw [difference_apply,difference_apply,map_sub,LinearMap.sub_apply,map_sub,
      ← v.pair_flip,← u.pair_flip,← v.pair,← u.pair]
    ring
  · intro x
    rw [difference_apply,difference_apply,map_sub,v.real,u.real,u.real_adjoint,v.real_adjoint]

theorem difference_central (hn : RealElement C N) (x : V) :
    N (u.difference v x) = u.difference v (N x) := by
  rw [difference_apply,difference_apply,map_sub,mem_ker.mp (v.contained _),
    mem_ker.mp (u.contained _),u.adjoint_kills hn,v.adjoint_kills hn,map_zero,map_zero]

theorem difference_lift (w : R.Splitting) (x : KernelQuotient C N) :
    u.difference v (w.lift x) = v.lift x - u.lift x := by
  rw [difference_apply,section_pair,section_pair]

theorem difference_sq (w : R.Splitting) (x : KernelQuotient C N) :
    u.difference v (u.difference v (w.lift x)) = 0 := by
  rw [difference_lift,map_sub,difference_lift,difference_lift,sub_self]

theorem difference_cube (x : V) :
    u.difference v (u.difference v (u.difference v x)) = 0 := by
  rw [difference_apply u v x,map_sub,map_sub,difference_sq,difference_sq,sub_zero]

theorem change_section (hn : RealElement C N) :
    ∃ g, Conjugate C C N N g ∧ ∀ z, g (u.lift z) = v.lift z := by
  obtain ⟨g,hg,he⟩ := truncatedExp_central (u.difference_real v)
    (u.difference_cube v) (u.difference_central v hn)
  refine ⟨g,hg,fun z ↦ ?_⟩
  rw [he,truncatedExp_apply,difference_sq,difference_lift,smul_zero,add_zero,add_sub_cancel]

end Reduction.Splitting
end BMSZ.Orbit.Parabolic
