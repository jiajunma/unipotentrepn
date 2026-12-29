import CombUnipotent.Orbit.ParabolicReductionModel

/-! # Real sections and images of subspaces in the radical quotient -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

/-- Take the image after restricting to ker N. -/
def kernelImage (C : ClassicalSpace V) (N : Module.End ℂ V) (F : Submodule ℂ V) :
    Submodule ℂ (KernelQuotient C N) :=
  (F.comap (ker N).subtype).map (projectKernel C N)

theorem mem_kernelImage {y : KernelQuotient C N} :
    y ∈ kernelImage C N F ↔ ∃ x : ker N, (x : V) ∈ F ∧ projectKernel C N x = y := Iff.rfl

namespace Reduction

structure Splitting (R : Reduction C N) where
  lift : KernelQuotient C N →ₗ[ℂ] V
  contained : ∀ x, lift x ∈ ker N
  right : ∀ x, projectKernel C N ⟨lift x,contained x⟩ = x
  real : Intertwines R.space.J C.J lift

variable (R : Reduction C N)

/-- A stable complement realizes the quotient, with inverse commuting with J. -/
def splitting (h : KernelComplement C N P) : R.Splitting where
  lift := P.subtype.comp h.equiv.symm.toLinearMap
  contained x := h.le (h.equiv.symm x).prop
  right x := h.equiv.apply_symm_apply x
  real := by
    intro x
    change (h.stable.op (h.equiv.symm x) : V) = (h.equiv.symm (R.space.J x) : V)
    apply congrArg Subtype.val
    apply h.equiv.injective
    rw [h.equiv.apply_symm_apply,h.equiv_real]
    have hx := R.real (Submodule.inclusion h.le (h.equiv.symm x))
      (h.le (h.stable _ (h.equiv.symm x).prop))
    rw [show projectKernel C N (Submodule.inclusion h.le (h.equiv.symm x)) = x from
      h.equiv.apply_symm_apply x] at hx
    exact hx.symm

namespace Splitting
variable {R} (u : R.Splitting)

theorem form (x y) : C.B (u.lift x) (u.lift y) = R.space.B x y := by
  have he := R.form ⟨u.lift x,u.contained x⟩ ⟨u.lift y,u.contained y⟩
  rw [u.right,u.right] at he
  exact he.symm

theorem injective : Function.Injective u.lift := by
  intro x y h
  exact (u.right x).symm.trans ((congrArg (projectKernel C N) (Subtype.ext h)).trans (u.right y))

theorem lift_project (x : ker N) (hx : (x : V) ∈ range u.lift) :
    u.lift (projectKernel C N x) = x := by
  obtain ⟨z,hz⟩ := hx
  have h : (⟨u.lift z,u.contained z⟩ : ker N) = x := Subtype.ext hz
  rw [← h,u.right]

theorem recover (hf : F ≤ range u.lift) :
    (kernelImage C N F).map u.lift = F := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [u.lift_project x (hf hx)]
    exact hx
  · intro hy
    obtain ⟨x,rfl⟩ := hf hy
    exact ⟨x,mem_kernelImage.mpr ⟨⟨u.lift x,u.contained x⟩,hy,u.right x⟩,rfl⟩

theorem image_lift (A : Submodule ℂ (KernelQuotient C N)) :
    kernelImage C N (A.map u.lift) = A := by
  ext z
  constructor
  · rintro ⟨x,⟨y,hy,h⟩,rfl⟩
    have he : (⟨u.lift y,u.contained y⟩ : ker N) = x := Subtype.ext h
    rwa [← he,u.right]
  · intro hz
    exact ⟨⟨u.lift z,u.contained z⟩,⟨z,hz,rfl⟩,u.right z⟩

end Splitting

theorem section_containing [FiniteDimensional ℂ V] (hn : RealElement C N)
    (hf : Hermitian.Stable C.J F) (hl : F ≤ ker N) (hd : Disjoint (radical C.B (ker N)) F) :
    ∃ u : R.Splitting, F ≤ range u.lift := by
  obtain ⟨P,hp,h⟩ := KernelComplement.containing hn hf hl hd
  refine ⟨R.splitting hp,fun x hx ↦ ⟨hp.equiv ⟨x,h hx⟩,?_⟩⟩
  exact congrArg Subtype.val (hp.equiv.symm_apply_apply _)

end Reduction
end BMSZ.Orbit.Parabolic
