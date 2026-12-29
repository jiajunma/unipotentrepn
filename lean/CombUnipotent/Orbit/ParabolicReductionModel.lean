import CombUnipotent.Orbit.ParabolicKernelComplement

/-! # A real classical space on the radical quotient from length-one strings -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

theorem projectKernel_congr [FiniteDimensional ℂ V] (hn : RealElement C N)
    {x y : ker N} (h : projectKernel C N x = projectKernel C N y) :
    projectKernel C N ⟨C.J x,kernel_stable hn _ x.prop⟩ =
      projectKernel C N ⟨C.J y,kernel_stable hn _ y.prop⟩ := by
  apply projectKernel_eq.mpr
  simpa only [map_sub] using radical_stable hn _ (projectKernel_eq.mp h)

variable [FiniteDimensional ℂ V]

namespace KernelComplement
variable (h : KernelComplement C N P)

omit [FiniteDimensional ℂ V] in
theorem lift_project (x : ker N) :
    projectKernel C N (Submodule.inclusion h.le (h.equiv.symm (projectKernel C N x))) =
      projectKernel C N x := h.equiv.apply_symm_apply _

end KernelComplement

def Reduction.ofHead {hn : RealElement C N} (a : Jordan.RealHead hn 0 P) : Reduction C N := by
  let h := KernelComplement.of_head a
  refine ⟨a.space.rebase h.equiv.symm,?_,?_,?_,?_⟩
  · change C.ε * (-1)^0 = C.ε
    simp
  · change C.d * (-1)^0 = C.d
    simp
  · intro x y
    change a.pairing (h.equiv.symm (projectKernel C N x))
      (h.equiv.symm (projectKernel C N y)) = _
    rw [a.pairing_apply]
    simp only [Nat.zero_div,pow_zero,one_apply_eq_self,one_mul]
    exact pairing_of_classes (h.lift_project x) (h.lift_project y)
  · intro x hx
    change h.equiv (h.stable.op (h.equiv.symm (projectKernel C N x))) = _
    rw [h.equiv_real]
    exact projectKernel_congr hn (h.lift_project x)

def reduction (hn : RealElement C N) : Reduction C N :=
  Reduction.ofHead (Jordan.real_head hn 0).choose_spec

end BMSZ.Orbit.Parabolic
