import CombUnipotent.Orbit.ParabolicReduction

/-! # Stable complements representing the radical quotient -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

structure KernelComplement (C : ClassicalSpace V) (N : Module.End ℂ V)
    (P : Submodule ℂ V) : Prop where
  stable : Hermitian.Stable C.J P
  disjoint : Disjoint (radical C.B (ker N)) P
  cover : radical C.B (ker N) ⊔ P = ker N

namespace KernelComplement
variable (h : KernelComplement C N P)

include h in
theorem le : P ≤ ker N := h.cover ▸ le_sup_right

include h in
theorem bijective :
    Function.Bijective ((projectKernel C N).comp (Submodule.inclusion h.le)) := by
  constructor
  · intro x y he
    have he' : (x : V) - y ∈ radical C.B (ker N) :=
      (projectKernel_eq (x := Submodule.inclusion h.le x) (y := Submodule.inclusion h.le y)).mp he
    exact Subtype.ext (sub_eq_zero.mp
      (Submodule.disjoint_def.mp h.disjoint _ he' (P.sub_mem x.prop y.prop)))
  · intro z
    obtain ⟨x,rfl⟩ := projectKernel_onto C N z
    obtain ⟨r,hr,p,hp,he⟩ := Submodule.mem_sup.mp
      (show (x : V) ∈ radical C.B (ker N) ⊔ P by rw [h.cover]; exact x.prop)
    refine ⟨⟨p,hp⟩,Eq.symm (projectKernel_eq.mpr ?_)⟩
    change (x : V) - p ∈ radical C.B (ker N)
    rwa [← he,add_sub_cancel_right]

def equiv : P ≃ₗ[ℂ] KernelQuotient C N := LinearEquiv.ofBijective _ h.bijective

theorem equiv_apply (x : P) : h.equiv x = projectKernel C N ⟨x,h.le x.prop⟩ := rfl

theorem equiv_real (x : P) :
    h.equiv (h.stable.op x) = projectKernel C N
      ⟨C.J x,h.le (h.stable x x.prop)⟩ := rfl

variable [FiniteDimensional ℂ V]

theorem of_head {hn : RealElement C N} (a : Jordan.RealHead hn 0 P) :
    KernelComplement C N P := by
  have he : Jordan.lower N 0 = radical C.B (ker N) := by
    rw [radical,orthogonal_ker hn.skew]
    simp [Jordan.lower,level]
    rfl
  exact ⟨a.stable,he ▸ a.disjoint,by rw [← he,a.cover]; simp⟩

theorem containing (hn : RealElement C N) (hf : Hermitian.Stable C.J F)
    (hl : F ≤ ker N) (hd : Disjoint (radical C.B (ker N)) F) :
    ∃ P, KernelComplement C N P ∧ F ≤ P := by
  obtain ⟨_,hj⟩ := square_exists C
  obtain ⟨T,_,ht,hh,he⟩ := hj.relative_complement (kernel_stable hn)
    ((radical_stable hn).sup hf) (sup_le inf_le_left hl)
  refine ⟨F ⊔ T,⟨hf.sup ht,?_,by rw [← sup_assoc,he]⟩,le_sup_left⟩
  apply Submodule.disjoint_def.mpr
  intro v hv hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  have hz := Submodule.disjoint_def.mp hh y (by
    simpa using (radical C.B (ker N) ⊔ F).sub_mem
      (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hx)) hy
  rw [hz,add_zero] at hv ⊢
  exact Submodule.disjoint_def.mp hd _ hv hx

end KernelComplement
end BMSZ.Orbit.Parabolic
