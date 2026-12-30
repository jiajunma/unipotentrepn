import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # A prime away from the scalar determines a unique branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A D : Type*} [CommRing A] [CommRing D] {ι : Type*}
  {v : A →+* (ι → D)} {s : A} {n : ℕ} {p : Ideal A}

/-- A prime off the scalar divisor cannot contain the
kernels of distinct component maps. -/
theorem graph_kernel_unique (hv : power_bound v s n)
    (hp : p.IsPrime) (hs : s ∉ p) {i j : ι}
    (hi : graph_kernel v i ≤ p) (hj : graph_kernel v j ≤ p) : i = j := by
  classical
  by_contra h
  obtain ⟨a,ha⟩ := hv (Pi.single i 1)
  have h₁ : s ^ n - a ∈ p := by
    apply hi
    rw [graph_kernel_mem,map_sub,map_pow,ha,Pi.sub_apply,Pi.mul_apply,
      Pi.single_eq_same,mul_one,sub_self]
  have h₂ : a ∈ p := by
    apply hj
    rw [graph_kernel_mem,ha,Pi.mul_apply,Pi.single_eq_of_ne (Ne.symm h),mul_zero]
  have h₃ := p.add_mem h₁ h₂
  rw [sub_add_cancel] at h₃
  exact hs (hp.mem_of_pow_mem n h₃)

/-- Each prime avoiding the scalar lies over a unique minimal
prime of the completed graph algebra. -/
theorem unique_branch_off_scalar
    (hv : power_bound v s n) (hm : minimalPrimes A = Set.range (graph_kernel v))
    (hp : p.IsPrime) (hs : s ∉ p) :
    ∃! q : minimalPrimes A, q.val ≤ p := by
  obtain ⟨q,hq,hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := p) bot_le
  refine ⟨⟨q,hq⟩,hle,?_⟩
  rintro ⟨r,hr⟩ hr'
  obtain ⟨i,rfl⟩ := hm.le hr
  obtain ⟨j,rfl⟩ := hm.le hq
  exact Subtype.ext (congrArg (graph_kernel v) (graph_kernel_unique hv hp hs hr' hle))

end BMSZ.Orbit.Eigenflag
