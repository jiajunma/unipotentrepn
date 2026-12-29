import CombUnipotent.Orbit.ParabolicRegularPlanes

/-! # Lifting and projecting real regular planes -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

theorem regular_iff_dim [FiniteDimensional ℂ V] {o : Bool}
    (hc : C.ε = if o then 1 else -1) (F : Submodule ℂ V) :
    RegularForm o C.B F ↔
      finrank ℂ (radical C.B F) = if o then 0 else finrank ℂ F % 2 := by
  refine ⟨fun h ↦ h.dim ?_,RegularForm.of_dim⟩
  intro ho x y
  rw [C.B_swap y x,hc,ho]
  simp

namespace Reduction.Splitting
variable {R : Reduction C N} (u : R.Splitting) {d : ℕ}
  {A : Submodule ℂ (KernelQuotient C N)}

theorem lift_le (A : Submodule ℂ (KernelQuotient C N)) : A.map u.lift ≤ ker N := by
  rintro _ ⟨x,_,rfl⟩
  exact u.contained x

theorem lift_disjoint (A : Submodule ℂ (KernelQuotient C N)) :
    Disjoint (radical C.B (ker N)) (A.map u.lift) := by
  apply Submodule.disjoint_def.mpr
  rintro _ hr ⟨x,_,rfl⟩
  have h : x = 0 := (u.right x).symm.trans (projectKernel_zero.mpr hr)
  rw [h,map_zero]

theorem lift_dim (A : Submodule ℂ (KernelQuotient C N)) :
    finrank ℂ (A.map u.lift) = finrank ℂ A :=
  (Submodule.equivMapOfInjective u.lift u.injective A).finrank_eq.symm

theorem lift_radical (A : Submodule ℂ (KernelQuotient C N)) :
    radical C.B (A.map u.lift) = (radical R.space.B A).map u.lift := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hz⟩
    refine ⟨y,⟨hy,fun z hw ↦ ?_⟩,rfl⟩
    exact (u.form _ _).symm.trans (hz _ ⟨z,hw,rfl⟩)
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rintro _ ⟨z,hw,rfl⟩
    exact (u.form _ _).trans (hz _ hw)

variable [FiniteDimensional ℂ V]

theorem lift_regular (hs : RowType C s 0) (A : Submodule ℂ (KernelQuotient C N)) :
    RegularForm (orthogonal s) C.B (A.map u.lift) ↔
      RegularForm (orthogonal s) R.space.B A := by
  rw [regular_iff_dim hs.sign,regular_iff_dim (R.eps.trans hs.sign),
    u.lift_radical,u.lift_dim,u.lift_dim]

theorem lift_plane (hs : RowType C s 0) (hA : RegularPlane R.space (orthogonal s) d A) :
    RegularPlane C (orthogonal s) d (A.map u.lift) :=
  ⟨u.real.image hA.stable,(u.lift_dim A).trans hA.dim,(u.lift_regular hs A).mpr hA.regular⟩

theorem project_plane (hs : RowType C s 0) (hf : F ≤ range u.lift)
    (hF : RegularPlane C (orthogonal s) d F) :
    RegularPlane R.space (orthogonal s) d (kernelImage C N F) := by
  have hl : F ≤ ker N := by
    intro x hx
    obtain ⟨y,rfl⟩ := hf hx
    exact u.contained y
  refine ⟨?_,?_,?_⟩
  · rw [← u.image hl]
    exact u.real_adjoint.image hF.stable
  · rw [← u.lift_dim,u.recover hf,hF.dim]
  · rw [← u.lift_regular hs,u.recover hf]
    exact hF.regular

end Reduction.Splitting
end BMSZ.Orbit.Parabolic
