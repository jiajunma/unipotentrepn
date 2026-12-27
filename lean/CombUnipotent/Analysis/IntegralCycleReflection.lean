import CombUnipotent.Analysis.IntegralMarkExists

/-! # Involutions in the stabilizer and their fixed strings -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x : Module.End ℂ V} {a b : ℂ} {m n : ℕ}
  {g h : V ≃ₗ[ℂ] V} {A : Submodule ℂ V} {v w : V}

namespace Reflection
variable (r : Reflection A C g)
include r

omit [FiniteDimensional ℂ V] in
theorem twice (z : V) : g (g z) = z := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp r.compl.codisjoint z
  rw [map_add,r.neg _ hu,r.pos _ hv,map_add,map_neg,r.neg _ hu,r.pos _ hv,neg_neg]

omit [FiniteDimensional ℂ V] in
theorem difference (z : V) : z - g z ∈ A := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp r.compl.codisjoint z
  rw [map_add,r.neg _ hu,r.pos _ hv,add_sub_add_right_eq_sub]
  exact A.sub_mem hu (A.neg_mem hu)

omit [FiniteDimensional ℂ V] in
theorem commute (hh : h ∈ C.complexK) (ha : ∀ z ∈ A, h z = z) (z : V) :
    g (h z) = h (g z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp r.compl.codisjoint z
  have hp : h v ∈ C.B.orthogonal A := by
    intro w hw
    change C.B w (h v) = 0
    rw [← ha w hw,(C.mem_complexK.mp hh).1]
    exact hv w hw
  rw [map_add h,map_add,map_add g,map_add h,r.neg _ hu,r.pos _ hv,r.pos _ hp,map_neg,ha u hu,
    r.neg _ hu]

end Reflection

omit [FiniteDimensional ℂ V] in
theorem fixes_string (hc : Central C x h) (hv : h v = v) :
    ∀ z ∈ stringSpan x v, h z = z := by
  change stringSpan x v ≤ LinearMap.eqLocus h.toLinearMap LinearMap.id
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (hc.power i v).symm.trans (congrArg (x^i) hv)

theorem StringHead.smaller (p : StringHead C x n a v)
    (h : ¬ (m = n ∧ b = a)) {z : V} (hz : z ∈ C.kernelEnd x m b)
    (hu : z ∈ stringSpan x v) : z ∈ C.kernelEnd x (m+1) b := by
  have hk : z ∈ ker x ⊓ stringSpan x v := ⟨(C.mem_kernelEnd x m b z|>.mp hz).1,hu⟩
  rw [p.kernel] at hk
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hk
  by_cases hc : c = 0
  · rw [hc,zero_smul]; exact Submodule.zero_mem _
  have hm := (p.bottom_mem m b).mp (by simpa [hc] using (C.kernelEnd x m b).smul_mem c⁻¹ hz)
  exact Submodule.smul_mem _ _ ((p.bottom_mem (m+1) b).mpr
    ⟨by exact Nat.lt_of_le_of_ne hm.1 (fun e ↦ h ⟨e,hm.2⟩),hm.2⟩)

end BMSZ.ClassicalSpace.PolarOrbit
