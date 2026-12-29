import CombUnipotent.LeviExtension.WittMiddle

/-! # Separation and nilpotence of the middle action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

variable (y z : End ℂ (middle Q E))

theorem middle_mul :
    middleLift hE (y * z) = middleLift hE y * middleLift hE z := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
  rw [mul_apply_eq_comp,middle_blocks,middle_blocks,middle_blocks]
  rfl

theorem grading_mul_middle : grading hE * middleLift hE y = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
  rw [mul_apply_eq_comp,middle_blocks,grading_blocks]
  simp

theorem middle_mul_grading : middleLift hE y * grading hE = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
  rw [mul_apply_eq_comp,grading_blocks,middle_blocks]
  simp

theorem middle_pow (n : ℕ) :
    middleLift hE y ^ (n+1) = middleLift hE (y ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,← middle_mul,pow_succ y (n+1)]

theorem middle_nilpotent (hy : IsNilpotent y) : IsNilpotent (middleLift hE y) := by
  obtain ⟨n,hn⟩ := hy
  refine ⟨n+1,?_⟩
  rw [middle_pow,pow_succ,hn,zero_mul,map_zero]

theorem middle_power (hy : IsNilpotent y) {n : ℕ} (hn : finrank ℂ V ≤ n) :
    middleLift hE y ^ n = 0 := by
  obtain ⟨r,hr⟩ := middle_nilpotent hE y hy
  apply LinearMap.ker_eq_top.mp
  rw [End.ker_pow_eq_ker_pow_finrank_of_le hn]
  exact top_unique ((LinearMap.ker_eq_top.mpr hr).symm.le.trans
    (End.ker_pow_le_ker_pow_finrank _ _))

end BMSZ.Theory.LeviExtension.CompactBase
