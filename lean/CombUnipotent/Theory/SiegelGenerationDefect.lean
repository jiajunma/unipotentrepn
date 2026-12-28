import CombUnipotent.Theory.SiegelGenerationLogarithm

/-! # Strict growth of the fixed subspace after one rotation -/

noncomputable section

namespace BMSZ.Theory.SiegelGeneration
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation
open SiegelEigenline NormedSpace

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

def fix (Y : H Q) := LinearMap.ker (Y.val.mulVecLin - LinearMap.id)

theorem fix_iff {Y : H Q} : v ∈ fix Y ↔ Y.val *ᵥ v = v := by
  rw [fix,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem divide {Y R : H Q} (h : Y.val *ᵥ v = R.val *ᵥ v) : v ∈ fix (R⁻¹ * Y) := by
  rw [fix_iff,mul_val,inv_val,← mulVec_mulVec,h,mulVec_mulVec,R.prop.1.unitary,one_mulVec]

theorem enlarge (hu : Q.Jᴴ = Q.T) (Y : H Q) (ne : Y ≠ 1) :
    ∃ R ∈ curved Q, fix Y < fix (R⁻¹ * Y) := by
  obtain ⟨v,z,hv,hz,he,h⟩ := SiegelEigenline.choose Y ne
  have h₀ := SiegelEigenline.norm_mul Y.prop.1.unitary hv he
  let a := real hu v h₀
  let R := a.curve 1
  have hr : R.val = exp (logarithm Q v z) := by
    change exp ((1:ℝ) • logarithm Q v z) = _
    rw [one_smul]
  refine ⟨R,⟨_,a,1,rfl⟩,lt_of_le_not_ge ?_ ?_⟩
  · intro w hw
    apply divide
    have hf := fix_iff.mp hw
    rw [hr,preserves hu Y.prop.1 he hz hf,hf]
  intro hle
  have hw : v ∈ fix (R⁻¹ * Y) := divide (by rw [hr,maps h hv h₀,he])
  apply hz
  exact smul_left_injective ℂ hv (he.symm.trans ((fix_iff.mp (hle hw)).trans (one_smul _ _).symm))

def defect (Y : H Q) := finrank ℂ (Fin m → ℂ) - finrank ℂ (fix Y)

theorem decrease {Y Z : H Q} (h : fix Y < fix Z) : defect Z < defect Y := by
  have he := Submodule.finrank_lt_finrank_of_lt h
  have hi := Submodule.finrank_le (fix Z)
  unfold defect
  omega

theorem generated (hu : Q.Jᴴ = Q.T) : Generated Q := by
  intro Y
  induction Y using (measure (defect (Q := Q))).wf.induction with
  | h Y ih =>
    by_cases he : Y = 1
    · rw [he]
      exact Submonoid.one_mem _
    obtain ⟨R,hr,hh⟩ := enlarge hu Y he
    have hs := ih (R⁻¹ * Y) (decrease hh)
    simpa only [mul_inv_cancel_left] using
      (Submonoid.closure (curved Q)).mul_mem (Submonoid.subset_closure hr) hs

theorem standard (b : Bool) (n : ℕ) : Generated (SiegelBasis.standard b n) :=
  generated (SiegelInfinitesimal.standard rfl)

end BMSZ.Theory.SiegelGeneration
