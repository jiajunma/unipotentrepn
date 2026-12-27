import CombUnipotent.Analysis.IntegralCycleReflection

/-! # Preserving a primitive witness under the other positive projectors -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x : Module.End ℂ V} {a b : ℂ} {m n : ℕ}
  {g h : V ≃ₗ[ℂ] V} {A : Submodule ℂ V} {v w : V}

theorem StringHead.project (p : StringHead C x n a v) (q : StringHead C x m b w)
    (r : Reflection (stringSpan x v) C g) (h : ¬ (m = n ∧ b = a)) :
    StringHead C x m b (w + g w) := by
  have hc := r.central p.tangent (string_stable x v)
  refine ⟨q.tangent,?_,?_,?_⟩
  · rw [map_add,hc.power,q.vanishes,map_zero,add_zero]
  · rw [map_add,hc.grade,q.grade,map_smul,smul_add]
  have ht : (x^m) w ∈ C.kernelEnd x m b :=
    (q.bottom_mem m b).mpr ⟨le_rfl,rfl⟩
  have hu := p.smaller h ((C.kernelEnd x m b).sub_mem ht (hc.stable_end m b _ ht))
    (r.difference ((x^m) w))
  obtain ⟨_,_,z,hz⟩ := (C.mem_kernelEnd x (m+1) b _).mp hu
  have ho := skew_pow q.tangent.1 (m+1) w z
  rw [q.vanishes,BilinForm.zero_left,hz] at ho
  have he := (mul_eq_zero.mp ho.symm).resolve_left (by simp)
  rw [map_sub,sub_eq_zero] at he
  have hk := (C.mem_complexK.mp r.compact).1
  have hg : C.B (g w) ((x^m) w) = C.B w (g ((x^m) w)) := by
    simpa only [r.twice] using hk w (g ((x^m) w))
  rw [map_add (x^m),hc.power,BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,
    hk,hg,← he,← two_mul,← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) q.anisotropic)

end BMSZ.ClassicalSpace.PolarOrbit
