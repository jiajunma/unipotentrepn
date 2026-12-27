import CombUnipotent.Analysis.IntegralMarkTraceRows

/-! # A central grading direction on the general linear deleted block -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


variable (hk : ker f = ker (C.momentLeft D f))

theorem deleted_trace (hq : q ∈ deleted D f) (a : ℂ) :
    tr q (D.S.eigenspace a) = tr q (removed C D f a) := by
  have h : ∀ x ∈ D.S.eigenspace a, q x ∈ removed C D f a :=
    fun x hx ↦ ⟨stable_grade hq.1 _ _ hx,deleted_range hq x⟩
  exact trace_subspace (stable_grade hq.1 a) (fun x hx ↦ h x hx.1) inf_le_left h

omit [FiniteDimensional ℂ W] in
theorem deleted_end_succ (hq : q ∈ deleted D f) (n : ℕ) (a : ℂ) :
    tr q (D.kernelEnd (C.momentRight D f) (n+1) a) = 0 := by
  apply trace_zero
  intro y hy
  obtain ⟨x,rfl⟩ := C.kernelEnd_succ_le_range D f n a hy
  exact (mem_deleted.mp hq).2 x

theorem deleted_row (hq : q ∈ deleted D f) (a : ℂ) :
    rowTrace D (C.momentRight D f) q 0 a = tr q (D.S.eigenspace a) := by
  rw [rowTrace,deleted_end_succ hq,sub_zero,deleted_trace hq]
  have hm : removed C D f a ≤ D.kernelEnd (C.momentRight D f) 0 a := by
    rw [D.kernelEnd_zero]
    intro y hy
    change f (C.bilAdjoint D f y) = 0 ∧ _
    rw [mem_ker.mp hy.2,map_zero]
    exact ⟨rfl,hy.1⟩
  have hk := stable_end (deleted_joint C hq).second 0 a
  have h : ∀ x ∈ D.kernelEnd (C.momentRight D f) 0 a, q x ∈ removed C D f a :=
    fun x hx ↦ ⟨(hk x hx).1.2,deleted_range hq x⟩
  exact trace_subspace hk (fun x hx ↦ h x (hm hx)) hm h

def scale (hk : ker f = ker (C.momentLeft D f)) : Module.End ℂ W := proj hk * D.S

include hk

omit [FiniteDimensional ℂ W] in
theorem scale_deleted (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hD : D.d = -1) : scale hk ∈ deleted D f := by
  rw [mem_deleted,D.mem_k]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    simp only [scale,mul_apply_eq_comp]
    rw [proj_symm,D.S_move,hD,proj_grade hk hd hf,neg_one_mul,neg_add_cancel]
  · ext x
    simp only [theta_apply,scale,mul_apply_eq_comp,proj_grade hk hd hf,D.S_sq]
  · intro x
    exact proj_zero hk _ (C.grading_mem_range D f hd hf ⟨x,rfl⟩)

theorem scale_trace (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hD : D.d = -1) :
    tr (scale hk) (D.S.eigenspace 1) = (finrank ℂ (removed C D f 1) : ℂ) := by
  have hp (x : W) (hx : x ∈ removed C D f 1) : scale hk x = x := by
    rw [scale,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp hx.1,one_smul,proj_ker hk x hx.2]
  have ht : Preserves (scale hk) (removed C D f 1) := fun x hx ↦ (hp x hx).symm ▸ hx
  have h : restricted ht = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext (hp _ x.prop)
  rw [deleted_trace (scale_deleted hk hd hf hD),ht.trace,h,trace_id]

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
