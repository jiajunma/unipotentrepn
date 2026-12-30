import CombUnipotent.Orbit.Eigenflag.TangentSpace
import CombUnipotent.Classical.Trace

/-! # Brackets generating the two orbit tangent spaces -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {A T : Module.End ℂ V}

/-- The tangent directions in the Cartan slice come from compact generators. -/
theorem fixed_directions_iff (ht : T ∈ C.p) :
  A ∈ orbit_directions C T ∧ A ∈ C.p ↔ ∃ D ∈ C.k, A = ⁅D,T⁆ := by
  constructor
  · rintro ⟨hdir, hp⟩
    obtain ⟨D, hD, hA⟩ := mem_directions.mp hdir
    subst A
    have hthetaT : C.theta T = -T := (C.mem_p.mp ht).2
    have htheta : C.theta ⁅D, T⁆ = -⁅C.theta D, T⁆ := by
      simp only [Ring.lie_def, map_sub, C.theta_mul, hthetaT]
      noncomm_ring
    have hcomm : ⁅C.theta D, T⁆ = ⁅D, T⁆ := by
      apply neg_inj.mp
      exact htheta.symm.trans (C.mem_p.mp hp).2
    let f : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
      LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T
    change f (C.theta D) = f D at hcomm
    refine ⟨C.compactPart D, C.compactPart_mem hD, ?_⟩
    change f D = f ((2 : ℂ)⁻¹ • (D + C.theta D))
    rw [map_smul, map_add, hcomm, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rintro ⟨D, hD, hA⟩
    subst A
    exact ⟨mem_directions.mpr ⟨D, (C.mem_k.mp hD).1, rfl⟩,
      C.lie_k_p hD ht⟩

/-- The complementary tangent directions come from noncompact generators. -/
theorem negative_directions_iff (ht : T ∈ C.p) :
  A ∈ orbit_directions C T ∧ A ∈ C.k ↔ ∃ D ∈ C.p, A = ⁅D,T⁆ := by
  constructor
  · rintro ⟨hA, hAk⟩
    obtain ⟨D, hD, hAD⟩ := mem_directions.mp hA
    subst A
    have ht' : C.theta T = -T := (C.mem_p.mp ht).2
    have htheta : C.theta ⁅D, T⁆ = -⁅C.theta D, T⁆ := by
      simp only [Ring.lie_def, map_sub, C.theta_mul, ht']
      noncomm_ring
    have hAk' : C.theta ⁅D, T⁆ = ⁅D, T⁆ := (C.mem_k.mp hAk).2
    have hcomm : ⁅C.theta D, T⁆ = -⁅D, T⁆ := by
      have h := congrArg (fun x : Module.End ℂ V => -x) (htheta.symm.trans hAk')
      simpa using h
    let f : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
      LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T
    change f (C.theta D) = -f D at hcomm
    refine ⟨C.noncompactPart D, C.noncompactPart_mem hD, ?_⟩
    change f D = f ((2 : ℂ)⁻¹ • (D - C.theta D))
    rw [map_smul, map_sub, hcomm, sub_neg_eq_add, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rintro ⟨D, hD, hAD⟩
    subst A
    exact ⟨mem_directions.mpr ⟨D, (C.mem_p.mp hD).1, rfl⟩,
      C.lie_p_p hD ht⟩

end BMSZ.Orbit.Eigenflag
