import CombUnipotent.Theory.FineExteriorWeightsMp

/-! # Recovering a coordinate line inside any invariant submodule -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open Set (powersetCard)
open Set.powersetCard
variable {I K : Type} [LinearOrder I] [Fintype I] [Group K]
    {ρ : K →* Matrix I I ℂ} {χ : K →* ℂ} {d : ℕ}

theorem flip_coordinate (i : I) (k : K) (hk : ρ k = flip i)
    (v : Coords I d) (s : powersetCard I d) :
    twisted ρ χ d k v s = (χ k * if i ∈ s.val then -1 else 1) * v s := by
  rw [← coords_sum v]
  simp only [map_sum,map_smul,Finset.sum_apply,Finset.mul_sum,flip_vector ρ χ i k hk]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases ht : t = s
  · subst t
    rw [Pi.single_eq_same,mul_one,mul_one,mul_comm]
  · rw [Pi.single_eq_of_ne (Ne.symm ht),mul_zero,mul_zero,mul_zero]

/-- Isolating a coordinate requires only lifts of the sign reversals.
The twists on the lifts may be nontrivial. -/
theorem coordinate_mem (hf : ∀ i, ∃ k, ρ k = flip i) (W : Submodule ℂ (Coords I d))
    (hw : ∀ k v, v ∈ W → twisted ρ χ d k v ∈ W) (s : powersetCard I d)
    {v : Coords I d} (hv : v ∈ W) (hs : v s ≠ 0) :
    Pi.single s 1 ∈ W := by
  have isolate (A : Finset (powersetCard I d)) :
      ∃ w ∈ W, w s ≠ 0 ∧ ∀ t ∈ A, t ≠ s → w t = 0 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨v,hv,hs,by simp⟩
    | @insert t A _ ih =>
      obtain ⟨w,hw',hws,hwA⟩ := ih
      by_cases he : t = s
      · subst t
        exact ⟨w,hw',hws,fun u hu h ↦ hwA u ((Finset.mem_insert.mp hu).resolve_left h) h⟩
      obtain ⟨i,his,hit⟩ := (exists_mem_notMem_iff_ne s t).mp (Ne.symm he)
      change i ∈ s.val at his
      change i ∉ t.val at hit
      obtain ⟨k,hk⟩ := hf i
      refine ⟨χ k • w - twisted ρ χ d k w,W.sub_mem (W.smul_mem _ hw') (hw _ _ hw'),?_,?_⟩
      · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,flip_coordinate i k hk,ite_eq_left his]
        have hχ : χ k ≠ 0 := (χ.toHomUnits k).ne_zero
        rw [mul_neg_one,neg_mul,sub_neg_eq_add,← two_mul]
        exact mul_ne_zero (by norm_num) (mul_ne_zero hχ hws)
      · intro u hu h
        rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,flip_coordinate i k hk]
        rcases Finset.mem_insert.mp hu with rfl|hu
        · rw [ite_eq_right hit,mul_one,sub_self]
        · rw [hwA u hu h,mul_zero,mul_zero,sub_self]
  obtain ⟨w,hw',hws,hwA⟩ := isolate Finset.univ
  apply (W.smul_mem_iff hws).mp
  have he : w s • (Pi.single s 1 : Coords I d) = w := by
    ext t
    by_cases ht : t = s
    · subst t
      simp
    · rw [Pi.smul_apply,Pi.single_eq_of_ne ht,smul_zero,hwA t (Finset.mem_univ _) ht]
  exact he.symm ▸ hw'

/-- A matrix supported on a permutation carries each exterior basis
line onto the line indexed by the image subset. -/
theorem permuting (σ : Equiv.Perm I) (k : K) (hk : ∀ i j, i ≠ σ j → ρ k i j = 0)
    (s t : powersetCard I d) (hs : s.val.map σ.toEmbedding = t.val) :
    twisted ρ χ d k (Pi.single s 1) t ≠ 0 := by
  intro h
  have hz : twisted ρ χ d k (Pi.single s 1) = 0 := by
    ext u
    by_cases he : u = t
    · subst u
      exact h
    rw [minor,Pi.zero_apply]
    obtain ⟨i,hi,hit⟩ := (exists_mem_notMem_iff_ne u t).mp he
    obtain ⟨l,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hi
    apply mul_eq_zero_of_right
    apply Matrix.det_eq_zero_of_row_eq_zero l
    intro j
    apply hk
    intro h
    rw [← mem_coe_iff,← hs] at hit
    exact hit (Finset.mem_map.mpr ⟨ofFinEmbEquiv.symm s j,
      (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨j,rfl⟩,h.symm⟩)
  have hinv := congrArg (twisted ρ χ d k⁻¹) hz
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,map_zero] at hinv
  have he : (Pi.single s 1 : Coords I d) = 0 := hinv
  have := congrFun he s
  simp at this

end BMSZ.Theory.FineExterior
