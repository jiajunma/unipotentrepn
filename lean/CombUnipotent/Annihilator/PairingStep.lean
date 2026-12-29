import CombUnipotent.Annihilator.IntegralChamber
import CombUnipotent.Annihilator.Integral

/-! # Increasing the real pairing across an integral mirror -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable [Fintype R.weyl] {μ ν : B.Weight}

omit [Fintype R.weyl] in
theorem moved_integral (hi : ν - μ ∈ R.weightGroup) (a : R.positive)
    (ha : R.integral μ a.val) : R.integral ν a.val := by
  obtain ⟨n,hn⟩ := hi _ a.prop
  obtain ⟨k,hk⟩ := ha
  rw [LinearMap.sub_apply,hk] at hn
  exact ⟨n+k,by rw [Int.cast_add,← hn,sub_add_cancel]⟩

theorem pairing_natural (a : R.positive)
    (ha : R.integral ν a.val) (hd : R.DominantWeight ν) :
    0 ≤ R.pairing a.val ν ∧
      (R.pairing a.val ν = 0 → R.reflect a ν = ν) := by
  have hkp := R.integral_nonneg ν hd a ha
  obtain ⟨k,hk⟩ := ha
  rw [hk,Complex.intCast_re] at hkp
  have he := R.pairing_reflect ν a k hk
  rw [R.pairing_comm] at he
  constructor
  · linarith [mul_nonneg hkp (R.pairing_pos a).le]
  intro hz
  have hn : (k : ℝ) = 0 := (mul_eq_zero.mp (he.symm.trans (by rw [hz,mul_zero]))).resolve_right
    (R.pairing_pos a).ne'
  have : k = 0 := by exact_mod_cast hn
  rw [R.reflect_apply,hk,this,Int.cast_zero,zero_smul,sub_zero]

theorem pairing_rise {ξ : B.Weight} (a : R.positive)
    (hn : (ξ (R.coroot a.val)).re < 0) (hi : R.integral ξ a.val)
    (ha : R.integral ν a.val) (hd : R.DominantWeight ν) :
    R.pairing ξ ν ≤ R.pairing (R.reflect a ξ) ν ∧
      (R.pairing ξ ν = R.pairing (R.reflect a ξ) ν → R.reflect a ν = ν) := by
  obtain ⟨n,he⟩ := hi
  rw [he,Complex.intCast_re] at hn
  obtain ⟨hp,hz⟩ := R.pairing_natural a ha hd
  rw [R.reflect_apply a ξ,he,R.pairing_sub]
  refine ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg hn.le hp],fun e ↦ hz ?_⟩
  exact (mul_eq_zero.mp (show (n : ℝ) * R.pairing a.val ν = 0 by linarith)).resolve_left hn.ne

theorem pairing_strict {ξ : B.Weight} (a : R.positive)
    (hn : (ξ (R.coroot a.val)).re < 0) (hi : R.integral ξ a.val)
    (ha : R.integral μ a.val) (hr : R.RegularWeight μ) (hd : R.DominantWeight μ) :
    R.pairing ξ μ < R.pairing (R.reflect a ξ) μ := by
  obtain ⟨hle,hf⟩ := R.pairing_rise a hn hi ha hd
  refine hle.lt_of_ne fun he ↦ hr _ a.prop ?_
  have ht := hf he
  rw [R.reflect_apply,sub_eq_self] at ht
  exact (smul_eq_zero.mp ht).resolve_right ((R.complete _).mp a.prop).1

end Flag.Roots
end BMSZ.Counting.Continuation.AV
