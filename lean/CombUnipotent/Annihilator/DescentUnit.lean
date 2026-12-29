import CombUnipotent.Annihilator.DescentSimple
import CombUnipotent.Annihilator.DescentRhoShift
import CombUnipotent.Annihilator.WallCoroot

/-! # A unit coroot pairing in the full integral lattice
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem rho_integral_full : R.rho ∈ R.fullWeights.Q := by
  intro a ha
  obtain ⟨w,u,hu⟩ := R.conjugate_simple ⟨a,ha⟩
  change w.val a = u.val.val at hu
  have hp : w.val a ∈ R.positive := hu.symm ▸ u.val.prop
  have h : w.val R.rho (R.coroot (w.val a)) = R.rho (R.coroot a) :=
    R.positive_transport w ⟨_,ha⟩ hp R.rho
  rw [hu] at h
  obtain ⟨n,hn⟩ := R.fullWeights.integral (R.rho_displacement w) _ u.val.prop
  rw [LinearMap.sub_apply,R.simple_rho,h] at hn
  exact ⟨n+1,by rw [Int.cast_add,Int.cast_one,← hn,sub_add_cancel]⟩

theorem unit_coroot (a : R.positive) :
    ∃ d ∈ R.fullWeights.Q, d (R.coroot a.val) = 1 := by
  obtain ⟨w,u,hu⟩ := R.conjugate_simple a
  have hp : w.val a.val ∈ R.positive := hu.symm ▸ u.val.prop
  refine ⟨w.val.symm R.rho,R.fullWeights.stable w⁻¹ _ R.rho_integral_full,?_⟩
  rw [← R.positive_transport w a hp,w.val.apply_symm_apply,hu,R.simple_rho]

theorem shift_to_wall (lam : B.Weight) (a : R.positive) (ha : R.integral lam a.val) :
    ∃ d ∈ R.fullWeights.Q, (lam+d) (R.coroot a.val) = 0 := by
  obtain ⟨d,hd,he⟩ := R.unit_coroot a
  obtain ⟨n,hn⟩ := ha
  refine ⟨-(n • d),R.fullWeights.Q.neg_mem (R.fullWeights.Q.zsmul_mem hd n),?_⟩
  rw [LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,zsmul_eq_mul,
    he,hn,mul_one,add_neg_cancel]

end BMSZ.Counting.Continuation.AV.Flag.Roots
