import CombUnipotent.Orbit.JordanHeads

/-! # Multiplicities and total dimension of the chosen Jordan strings -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} {P : Submodule ℂ V} {n m : ℕ} {H : ℕ → Submodule ℂ V}

theorem dim_lower (T : Module.End ℂ V) (n : ℕ) :
    finrank ℂ (lower T n) = column T (n+1) + finrank ℂ (ker (T^n)) := by
  have h := Parabolic.dim_image (lower T n) (T^n)
  rw [lower_map,inf_eq_left.mpr (lower_small T n)] at h
  exact h.symm

theorem Head.dim (h : Head T n P) :
    finrank ℂ P + column T (n+1) = column T n := by
  have hl := Hermitian.dim_sup h.disjoint
  rw [h.cover,dim_lower] at hl
  have hk (i : ℕ) : powerRank T i + finrank ℂ (ker (T^i)) = finrank ℂ V :=
    (T^i).finrank_range_add_finrank_ker
  have h₀ := hk n
  have h₁ := hk (n+1)
  have h₂ := rank_step T n
  omega

theorem dimension_partial (hh : ∀ i, Head T i (H i)) (m : ℕ) :
    (∑ i ∈ Finset.range m, (i+1) * finrank ℂ (H i)) +
      m * column T m + powerRank T m = finrank ℂ V := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rw [rank_step,(hh m).dim.symm] at ih
    rw [← ih]
    ring

theorem dimension (hh : ∀ i, Head T i (H i)) (ht : T^m = 0) :
    (∑ i ∈ Finset.range m, (i+1) * finrank ℂ (H i)) = finrank ℂ V := by
  have he := dimension_partial hh m
  rw [column,powerRank,ht,range_zero,inf_bot_eq,finrank_bot,mul_zero,add_zero,add_zero] at he
  exact he

omit [FiniteDimensional ℂ V] in
theorem member_le (s : Finset ℕ) (M : ℕ → Submodule ℂ V) {i : ℕ} (hi : i ∈ s) :
    M i ≤ ⨆ j ∈ s, M j := le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem dim_bound (s : Finset ℕ) (M : ℕ → Submodule ℂ V) :
    finrank ℂ (⨆ i ∈ s, M i : Submodule ℂ V) ≤ ∑ i ∈ s, finrank ℂ (M i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have he : (⨆ i ∈ insert a s, M i) = M a ⊔ ⨆ i ∈ s, M i := by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (sup_le ?_ ?_)
      · rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_sup_left
        · exact (member_le s M hi).trans le_sup_right
      · exact member_le _ M (Finset.mem_insert_self _ _)
      · exact iSup₂_le fun i hi ↦ member_le _ M (Finset.mem_insert_of_mem hi)
    rw [he]
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (M a) (⨆ i ∈ s, M i)
    omega

/-- In the real case the same quotient is computed by the radical
of the primitive Hermitian form. -/
theorem primitive_rad {C : ClassicalSpace V} (h : RealElement C T) (n : ℕ) :
    (h.form n).rad (ker (T^(n+1))) = lower T n := by
  ext x
  exact h.rad_iff n x

end BMSZ.Orbit.Jordan
