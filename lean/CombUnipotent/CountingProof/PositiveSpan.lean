import CombUnipotent.CountingProof.CartanReindex

/-! # The positive part of an integral eigenbasis -/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module
open scoped Classical

theorem positive_span {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (H : Module.End ℂ V) (b : Basis ι ℂ V) (w : ι → ℤ)
    (hb : ∀ i, H (b i) = (w i : ℂ) • b i)
    (u : V) (a : ℤ) (ha : 0 < a) (hu : H u = (a : ℂ) • u) :
    u ∈ Submodule.span ℂ (b '' {i | 0 < w i}) := by
  -- Compute the coordinates of H u using the eigenbasis.
  have hdiag : H u = b.equivFun.symm (fun i => (w i : ℂ) * b.equivFun u i) := by
    calc
      H u = H (∑ i, b.equivFun u i • b i) := by rw [b.sum_equivFun]
      _ = _ := by
        rw [map_sum, b.equivFun_symm_apply]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul, hb, smul_smul, mul_comm]
  -- The eigenvector equation forces every coordinate of a different weight to vanish.
  have hzero (i : ι) (hi : w i ≠ a) : b.equivFun u i = 0 := by
    have hx : b.equivFun (H u) i = (w i : ℂ) * b.equivFun u i := by
      rw [hdiag, LinearEquiv.apply_symm_apply]
    rw [hu, map_smul, Pi.smul_apply, smul_eq_mul] at hx
    have hne : (w i : ℂ) ≠ (a : ℂ) := by exact_mod_cast hi
    exact (mul_eq_zero.mp (show ((w i : ℂ) - (a : ℂ)) * b.equivFun u i = 0 by
      rw [sub_mul, hx, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  -- Each surviving summand belongs to the span of the positive-weight vectors.
  rw [← b.sum_equivFun u]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : w i = a
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i, show 0 < w i from hi.symm ▸ ha, rfl⟩
  · rw [hzero i hi, zero_smul]
    exact Submodule.zero_mem _

end BMSZ.Counting.DualGroup

end
