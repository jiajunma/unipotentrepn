import CombUnipotent.Orbit.Eigenflag.LateVelocity

/-! # The alternating rank constraint at the collapsed power -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- At the exceptional power the remaining quotient has
dimension at most one. The alternating variation vanishes there. -/
theorem gap_velocity (ht : T ∈ C.g) (ha : A ∈ C.g) (h : PairSpace C T j P)
    (hk : P ≤ ker A) (hm : middle_minors C P T A)
    (hs : C.ε * (-1)^j = 1) (hd : column T j = finrank ℂ P + 1)
    {u : V} (hu : (T^(j+1)) u = 0) :
    power_variation T A (j+1) u ∈ range (T^(j+1)) := by
  by_cases he : (T^j) u ∈ P
  · exact on_plane_velocity ht h hk hm he
  rw [← orthogonal_ker_pow ht,BilinForm.mem_orthogonal_iff]
  intro v hv
  obtain ⟨c,hc⟩ := reduce_line h.upper hd (mem_prelevel.mpr (mem_ker.mpr hu)) he
    (mem_prelevel.mpr hv)
  have hw : (T^j) (v - c • u) ∈ P := by rwa [map_sub,map_smul]
  obtain ⟨z,hz⟩ := on_plane_velocity ht h hk hm hw
  have hy := variation_adjoint ht ha (j+1) (v - c • u) u
  rw [← hz,skew_pow ht,hu,map_zero,mul_zero,BilinForm.sub_left,
    BilinForm.smul_left,alternating_variation ht ha hs,mul_zero,sub_zero] at hy
  exact (mul_eq_zero.mp hy.symm).resolve_left (by simp)

/-- The only power possibly changed by collapse has the
required rank equations in both the ordinary and exceptional rows. -/
theorem middle_power (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (ha : A ∈ C.g) (hz : P ≤ ker A) (hm : middle_minors C P T A)
    {u : V} (hu : (T^(position xs k+1)) u = 0) :
    power_variation T A (position xs k+1) u ∈ range (T^(position xs k+1)) := by
  obtain ⟨h,hd⟩ := (single_pair_iff hp ht (top_columns hp hk h₂ hc)).mp hP
  have hg := gap_pattern hp hk h₂ hc
  split at hg
  · rename_i ho
    have hs := sign_at_gap hp.sorted hk h₂ ho
    rw [← he] at hs
    exact gap_velocity ht ha h hz hm hs (by omega) hu
  · have hq : P = level T (position xs k) :=
      Submodule.eq_of_le_of_finrank_eq h.upper (hd.trans hg.1.symm)
    exact on_plane_velocity ht h hz hm (by rw [hq]; exact mem_prelevel.mpr (mem_ker.mpr hu))

end BMSZ.Orbit.Eigenflag
