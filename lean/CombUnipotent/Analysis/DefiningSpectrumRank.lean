import CombUnipotent.Analysis.DefiningSpectrum
import CombUnipotent.Analysis.RootDensity

/-! # The rank bound from the two projections to the grading -/

noncomputable section
namespace BMSZ.ClassicalSpace.PositiveDiagonal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {a : C.realGroup} (D : PositiveDiagonal a n)
  (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)

include ha in
theorem expanding_coord (i j : {i // 1 < D.d i}) : D.b.coord i.val (C.S (D.b j.val)) = 0 := by
  have hj : 0 < D.d j.val := D.pos j.val
  have h := reciprocal ha hj.ne' _ (D.eigen j.val)
  rw [C.S_apply,map_smul,D.coord_eigen h]
  · rw [smul_zero]
  · exact ne_of_gt (lt_trans (inv_lt_one_of_one_lt₀ j.property) i.property)

include ha in
theorem grade_bound [FiniteDimensional ℂ V] (r : ℂ) (hr : r * r = 1) :
    Fintype.card {i // 1 < D.d i} ≤
      Module.finrank ℂ (Module.End.eigenspace C.S r) := by
  classical
  let v : {i // 1 < D.d i} → Module.End.eigenspace C.S r := fun i ↦
    ⟨D.b i.val + r • C.S (D.b i.val), by
      rw [Module.End.mem_eigenspace_iff, map_add, map_smul, C.S_sq, smul_add, smul_smul,
        hr, one_smul, add_comm]⟩
  have hv : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_
    have he := congrArg ((D.b.coord i.val).comp (Module.End.eigenspace C.S r).subtype) hf
    rw [map_sum,map_zero,Finset.sum_eq_single i] at he
    · rw [map_smul] at he
      change f i • D.b.coord i.val (D.b i.val + r • C.S (D.b i.val)) = 0 at he
      rw [map_add,map_smul,D.expanding_coord ha,smul_zero,add_zero] at he
      simpa using he
    · intro j _ h
      rw [map_smul]
      change f j • D.b.coord i.val (D.b j.val + r • C.S (D.b j.val)) = 0
      rw [map_add,map_smul,D.expanding_coord ha,smul_zero,add_zero]
      simp [Module.Basis.coord_apply, show i.val ≠ j.val from fun he ↦ h (Subtype.ext he.symm)]
    · simp
  exact hv.fintype_card_le_finrank

include ha in
theorem expanding_bound [FiniteDimensional ℂ V] :
    Fintype.card {i // 1 < D.d i} ≤ min C.gradingSignature.1 C.gradingSignature.2 :=
  le_min (D.grade_bound ha 1 (one_mul _)) (D.grade_bound ha (-1) (by norm_num))

end BMSZ.ClassicalSpace.PositiveDiagonal

namespace BMSZ.Analysis.RootDensity.Signature
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (R : Signature) (C : ClassicalSpace V)

/-- The rank argument only needs the grading dimensions and the
quaternionic real structure when a weight has two copies. -/
structure Fits : Prop where
  signature : C.gradingSignature = (R.p,R.q)
  quaternionic : R.copies = 2 → C.ε * C.d = -1

theorem rank_eq_div : R.rank = min R.p R.q / R.copies := by
  obtain ⟨s,p,q,h⟩ := R
  cases s <;> unfold Valid at h <;> simp only [rank,copies] <;> omega

theorem copies_cases : R.copies = 1 ∨ R.copies = 2 := by
  obtain ⟨s,p,q,h⟩ := R
  cases s <;> simp [copies]

open ClassicalSpace in
theorem fits_orthogonal (h : R.kind = .B ∨ R.kind = .D) :
    R.Fits (orthogonal R.p R.q) :=
  ⟨orthogonal_signature _ _, fun h' ↦ by rcases h with h|h <;> simp [copies,h] at h'⟩

open ClassicalSpace in
theorem fits_symplectic (h : R.kind = .C ∨ R.kind = .M) :
    R.Fits (symplectic R.p) := by
  have hv := R.valid
  refine ⟨?_, fun h' ↦ by rcases h with h|h <;> simp [copies,h] at h'⟩
  rw [symplectic_signature]
  rcases h with h|h <;> simp [Valid,h] at hv <;> rw [hv]

open ClassicalSpace in
theorem fits_Cstar (h : R.kind = .Cstar) :
    R.Fits (quaternionicSymplectic (R.p/2) (R.q/2)) := by
  have hv := R.valid
  simp [Valid,h] at hv
  refine ⟨?_,fun _ ↦ ?_⟩
  · rw [quaternionicSymplectic_signature]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · change (-1 : ℂ) * 1 = -1
    rw [mul_one]

open ClassicalSpace in
theorem fits_Dstar (h : R.kind = .Dstar) :
    R.Fits (quaternionicOrthogonal R.p) := by
  have hv := R.valid
  simp [Valid,h] at hv
  refine ⟨?_,fun _ ↦ ?_⟩
  · rw [quaternionicOrthogonal_signature,hv]
  · change (1 : ℂ) * -1 = -1
    rw [one_mul]

end BMSZ.Analysis.RootDensity.Signature
