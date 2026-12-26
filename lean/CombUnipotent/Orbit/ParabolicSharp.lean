import CombUnipotent.Orbit.ParabolicRank

/-! # Recognizing the open representatives from three ranks -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {o : Bool}

theorem RegularForm.of_bound {B : LinearMap.BilinForm ℂ V} {S : Submodule ℂ V}
    (hr : B.IsRefl) (hd : finrank ℂ (radical B S) ≤ if o then 0 else finrank ℂ S % 2) :
    RegularForm o B S := by
  by_cases hz : finrank ℂ (radical B S) = 0
  · exact .inl (B.nondegenerate_restrict_of_disjoint_orthogonal hr
      (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hz)))
  split at hd
  · omega
  · exact .inr ⟨by simpa using ‹¬ o = true›,Nat.odd_iff.mpr (by omega),by omega⟩

namespace Parabolic

variable {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}

/-- Rank thresholds on the whole matrix. There is no condition on
the relative position of the off-diagonal blocks in this definition. -/
structure Sharp (o : Bool) (k : ℕ) (N : Module.End ℂ V) (X : Module.End ℂ U) : Prop where
  one : finrank ℂ (ker X) ≤ k + (finrank ℂ (ker N) - k) +
    (if o then (k - finrank ℂ (ker N)) % 2 else 0)
  two : finrank ℂ V ≤ powerRank X 2 + (finrank ℂ (ker N) - k) +
    (if o then 0 else (finrank ℂ (ker N) - k) % 2)
  three : powerRank N 1 ≤ powerRank X 3

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem disjoint_of_three (hr : powerRank P.N 1 ≤ powerRank P.block 3) :
    Disjoint P.residual (range P.N) := by
  let M := (range P.N).map P.columnMap
  have hi : range (P.block^3) ≤ M := by
    rw [P.block_pow 1,range_comp,pow_one]
    exact Submodule.map_mono (range_comp_le_range _ _)
  have hd := dim_image (range P.N) P.columnMap
  rw [ker_columnMap] at hd
  have hl : finrank ℂ (range P.N) ≤ finrank ℂ M := by
    rw [powerRank,pow_one] at hr
    exact hr.trans (Submodule.finrank_mono hi)
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  unfold M at hl
  omega

namespace Compatible
variable (h : P.Compatible C D)
include h

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem corner_refl : (P.corner D).IsRefl := by
  intro w z hw
  change D (P.T w) z = 0 at hw
  change D (P.T z) w = 0
  simpa [hw] using h.corner z w

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem rank_two_formula :
    powerRank P.block 2 + finrank ℂ (radical C.B P.residual) + finrank ℂ P.residual =
      finrank ℂ V := by
  have he := P.rank_two
  rw [h.range_middle,← radical,BilinForm.finrank_orthogonal C.nondegenerate] at he
  rw [he,Nat.sub_add_cancel (Submodule.finrank_le _)]

theorem defect (hi : Disjoint (range P.N) (range P.S)) :
    finrank ℂ (ker P.S) + finrank ℂ (ker P.N) =
      finrank ℂ U + finrank ℂ P.residual := by
  have hm : finrank ℂ (range P.middle) = finrank ℂ V - finrank ℂ P.residual := by
    rw [h.range_middle,BilinForm.finrank_orthogonal C.nondegenerate]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (range P.N) (range P.S)
  rw [← Parabolic.range_middle,hm,hi.eq_bot,finrank_bot] at hr
  have ha := P.N.finrank_range_add_finrank_ker
  have hb := P.S.finrank_range_add_finrank_ker
  rw [h.dual_dim] at hb
  have := Submodule.finrank_le P.residual
  omega

theorem representative (ho : C.ε = if o then 1 else -1)
    (hi : Disjoint (range P.N) (range P.S)) (he : P.Extended)
    (hr : Sharp o (finrank ℂ U) P.N P.block) : P.Representative C D o := by
  have h₁ := hr.one
  have h₂ := hr.two
  rw [(h.split he hi).column_one] at h₁
  have ht := h.rank_two_formula
  have hd := h.defect hi
  refine ⟨h,ho,hi,?_⟩
  by_cases hl : finrank ℂ (ker P.N) ≤ finrank ℂ U
  · left
    refine ⟨Submodule.finrank_eq_zero.mp (by split at h₂ <;> omega),he,
      RegularForm.of_bound h.corner_refl ?_⟩
    rw [h.corner_radical he]
    cases o <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢ <;> omega
  right
  have hd' : finrank ℂ (ker P.S) = 0 := by split at h₁ <;> omega
  have hz := Submodule.finrank_eq_zero.mp hd'
  refine ⟨?_,?_,RegularForm.of_bound (reflexive C) ?_,?_⟩
  · have hm := dim_image (ker P.N) P.A
    rw [inf_comm,← residual] at hm
    apply Submodule.eq_top_of_finrank_eq
    omega
  · rw [radical,orthogonal_ker h.middle,disjoint_iff,← inf_assoc,inf_comm (ker P.A)]
    exact (disjoint_of_three hr.three).eq_bot
  · split_ifs at h₂ ⊢ <;> omega
  · rw [Extended,hz,bot_sup_eq] at he
    exact ker_eq_top.mp he

end Compatible

theorem Representative.sharp (h : P.Representative C D o) :
    Sharp o (finrank ℂ U) P.N P.block := by
  constructor
  · rw [h.splits.column_one,h.dim_residual,h.dim_topKernel,add_assoc]
  · have ht := h.rank_two_formula
    rw [h.dim_radical,h.dim_residual] at ht
    omega
  · exact (h.rank_tail h.disjoint 0).symm.le

end Parabolic
end BMSZ.Orbit
