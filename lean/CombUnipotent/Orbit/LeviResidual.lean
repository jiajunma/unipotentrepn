import CombUnipotent.Orbit.LeviLevel

/-! # Exact ranks on the residual quotient and the unique inducing flag -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace
open HalfFlag (ker_up outer_rank)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {d : ℕ → ℕ} {i j : ℕ}
  {P : Submodule ℂ V} {xs bs : DualPart}

theorem range_mod (ht : T ∈ C.g) (P : Submodule ℂ V) (n : ℕ) :
    modDim (range (T^n)) P = finrank ℂ ((C.B.orthogonal P).map (T^n)) := by
  have h := outer_rank ht (C.B.orthogonal P) n
  rw [BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)] at h
  have := modDim_inf (range (T^n)) P
  unfold powerRank at h
  omega

theorem range_exact (ht : T ∈ C.g) (hd : Monotone d) (hl : d i ≤ j) (hr : j ≤ d (i+1)) :
    finrank ℂ ((C.B.orthogonal (space T d)).map (T^(i+j))) +
      finrank ℂ ((space T d).map (T^i)) = powerRank T (2*i+j) := by
  have hk : ker (T^i) ⊓ range (T^(i+j)) ≤ space T d :=
    (inf_le_inf_left _ (image_pow_le T (Nat.add_le_add_left hl i))).trans (layer_le T d i)
  have hu : space T d ≤ (ker (T^i) ⊓ space T d) ⊔ range (T^(i+j)) := by
    refine space_le fun k ↦ ?_
    rcases le_or_gt k i with h|h
    · exact le_sup_of_le_left (le_inf (inf_le_left.trans (ker_up T h)) (layer_le T d k))
    have := hr.trans (hd h)
    exact le_sup_of_le_right (inf_le_right.trans (image_pow_le T (by omega)))
  rw [← range_mod ht,modDim_exact hk hu,← range_comp,← Module.End.mul_eq_comp,← pow_add,
    show i+(i+j) = 2*i+j by omega]
  rfl

theorem residual_exact (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE)
    (hl : cut xs bs i ≤ j) (hr : j ≤ cut xs bs (i+1)) :
    residualRank C T (space T (cut xs bs)) j +
      2 * finrank ℂ ((space T (cut xs bs)).map (T^i)) = powerRank T (2*i+j) := by
  have h := modDim_exact (level_lower ht hc hs hb hl) (level_upper ht (cut_mono hs hb) hr)
  rw [← Submodule.map_comp,← Module.End.mul_eq_comp,← pow_add] at h
  rw [← range_exact ht (cut_mono hs hb) hl hr,← h,residualRank]
  omega

theorem residual_columns (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (j : ℕ) :
    residualRank C T (space T (cut xs bs)) j = ranks xs j := by
  obtain ⟨i,hl,hr⟩ := cut_exists xs bs j
  have h := residual_exact ht hc hs hb hl hr
  have hm : powerRank T (2*i+j) = ranks (glRaw xs bs) (2*i+j) := hc _
  rw [gl_rank hc hs hb,hm,merge_rank hs hb hl hr] at h
  omega

theorem flag (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) :
    Flag C T xs bs (space T (cut xs bs)) :=
  ⟨null ht _,invariant _ _,gl_columns hc hs hb,residual_columns ht hc hs hb⟩

/-- Whenever the raw merge occurs, it has one and only one
inducing subspace with these two Jordan types. -/
theorem flag_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) :
    Flag C T xs bs P ↔ P = space T (cut xs bs) :=
  ⟨fun h ↦ h.unique ht hc hs hb,fun h ↦ h.symm ▸ flag ht hc hs hb⟩

theorem unique_flag (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) : ∃! P, Flag C T xs bs P :=
  ⟨_,flag ht hc hs hb,fun _ h ↦ h.unique ht hc hs hb⟩

end BMSZ.Orbit.Levi
