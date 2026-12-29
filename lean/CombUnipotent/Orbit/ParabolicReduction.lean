import CombUnipotent.Orbit.ParabolicLargeSlice
import CombUnipotent.Orbit.PrimitiveSpace

/-!
# The quotient of ker N by its radical, JAMS pp. 94–95

The quotient uses submodules of the kernel itself. The classical form
and real structure below are specified on every representative.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

/-- The space in the target of A.4(c). -/
abbrev KernelQuotient (C : ClassicalSpace V) (N : Module.End ℂ V) :=
  (ker N) ⧸ (radical C.B (ker N)).comap (ker N).subtype

def projectKernel (C : ClassicalSpace V) (N : Module.End ℂ V) :
    ker N →ₗ[ℂ] KernelQuotient C N :=
  ((radical C.B (ker N)).comap (ker N).subtype).mkQ

theorem projectKernel_onto (C : ClassicalSpace V) (N : Module.End ℂ V) :
    Function.Surjective (projectKernel C N) := Submodule.mkQ_surjective _

theorem projectKernel_eq {x y : ker N} :
    projectKernel C N x = projectKernel C N y ↔ (x : V) - y ∈ radical C.B (ker N) :=
  Submodule.Quotient.eq _

theorem projectKernel_zero {x : ker N} :
    projectKernel C N x = 0 ↔ (x : V) ∈ radical C.B (ker N) :=
  Submodule.Quotient.mk_eq_zero _

theorem pairing_of_classes {x x' y y' : ker N}
    (hx : projectKernel C N x = projectKernel C N x')
    (hy : projectKernel C N y = projectKernel C N y') :
    C.B (x : V) y = C.B (x' : V) y' := by
  have h : C.B (x - (x' : V)) y = 0 := by
    rw [C.B_swap, (projectKernel_eq.mp hx).2 _ y.prop,mul_zero]
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h
  have h' : C.B (x' : V) (y - (y' : V)) = 0 := (projectKernel_eq.mp hy).2 _ x'.prop
  rw [map_sub,sub_eq_zero] at h'
  exact h.trans h'

theorem kernel_stable (hn : RealElement C N) : Hermitian.Stable C.J (ker N) := by
  simpa using hn.stable_ker 1

theorem radical_stable [FiniteDimensional ℂ V] (hn : RealElement C N) :
    Hermitian.Stable C.J (radical C.B (ker N)) := by
  rw [radical,orthogonal_ker hn.skew]
  exact Stable.inter (kernel_stable hn)
    (Intertwines.range (show Intertwines C.J C.J N from hn.real))

/-- The quotient form and J are determined by descent. A Cartan operator
is part of the chosen model, but is absent from the orbit relation. -/
structure Reduction (C : ClassicalSpace V) (N : Module.End ℂ V) where
  space : ClassicalSpace (KernelQuotient C N)
  eps : space.ε = C.ε
  dot : space.d = C.d
  form : ∀ x y : ker N, space.B (projectKernel C N x) (projectKernel C N y) = C.B x y
  real : ∀ (x : ker N) (h : C.J x ∈ ker N),
    space.J (projectKernel C N x) = projectKernel C N ⟨C.J x,h⟩

theorem Reduction.independent (hn : RealElement C N) (R R' : Reduction C N) :
    R.space.B = R'.space.B ∧ R.space.J = R'.space.J := by
  constructor
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := projectKernel_onto C N x
    obtain ⟨y,rfl⟩ := projectKernel_onto C N y
    rw [R.form,R'.form]
  · apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := projectKernel_onto C N x
    exact (R.real x (kernel_stable hn _ x.prop)).trans (R'.real x (kernel_stable hn _ x.prop)).symm

end BMSZ.Orbit.Parabolic
