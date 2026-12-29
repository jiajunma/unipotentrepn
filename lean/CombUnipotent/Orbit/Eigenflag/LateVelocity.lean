import CombUnipotent.Orbit.Eigenflag.EarlyVelocity

/-! # The late power variations by skew adjunction -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem killed_perp (ha : A ∈ C.g) (hk : P ≤ ker A) (u : V) :
    A u ∈ C.B.orthogonal P := by
  rw [BilinForm.mem_orthogonal_iff]
  intro v hv
  simpa only [mem_ker.mp (hk hv),map_zero,LinearMap.zero_apply,zero_add] using ha v u

omit [FiniteDimensional ℂ V] in
theorem late_bottom (h : PairSpace C T j P) (hi : j ≤ i) {u : V}
    (hu : (T^(i+2)) u = 0) : (T^(i+1)) u ∈ P := by
  refine h.lower ⟨mem_ker.mpr ?_,image_pow_le T (Nat.succ_le_succ hi) ⟨u,rfl⟩⟩
  rw [← mul_apply_eq_comp,← pow_succ']
  exact hu

/-- Beyond the cut the variation factors through a power of
the middle. Its range lies in the ambient image by orthogonality. -/
theorem late_velocity (ht : T ∈ C.g) (ha : A ∈ C.g) (h : PairSpace C T j P)
    (hk : P ≤ ker A) (hm : middle_minors C P T A) (hi : j ≤ i)
    {u : V} (hu : (T^(i+2)) u = 0) :
    power_variation T A (i+2) u ∈ range (T^(i+2)) := by
  have hb := late_bottom h hi hu
  have hb' : (T^i) (T u) ∈ P := by rwa [← mul_apply_eq_comp,← pow_succ]
  have hv := middle_minors_iff.mp hm i _ (killed_perp ht h.killed u) hb'
  obtain ⟨_,⟨z,hz,rfl⟩,p,hp,he⟩ := Submodule.mem_sup.mp hv
  have eq : power_variation T A (i+2) u = (T^(i+1)) (z + A u) := by
    conv_lhs => rw [power_variation,variation_right]
    rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.add_apply,
      mul_apply_eq_comp,mul_apply_eq_comp,mem_ker.mp (hk hb),zero_add,← he,
      map_add T,map_add T,mem_ker.mp (h.killed hp),add_zero]
    rw [pow_succ',mul_apply_eq_comp,map_add (T^i),map_add]
  rw [eq,← orthogonal_ker_pow ht,BilinForm.mem_orthogonal_iff]
  intro v hv
  apply reflexive C
  rw [skew_pow ht]
  have hz' := (C.B.orthogonal P).add_mem hz (killed_perp ha hk u)
  rw [show C.B (z + A u) ((T^(i+1)) v) = 0 from reflexive C _ _
    (hz' _ (late_bottom h hi (mem_ker.mp hv))),mul_zero]

end BMSZ.Orbit.Eigenflag
