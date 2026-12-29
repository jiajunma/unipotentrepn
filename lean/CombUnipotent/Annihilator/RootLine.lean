import CombUnipotent.Annihilator.WeightTwo

/-! # Root lines in a self-normalizing Cartan

Bracket with an opposite root vector and use the composite at weight two.
-/

namespace BMSZ.Counting.Continuation.AV.Flag

open Module LieModule

variable {D : LieData} {B : Flag D}

theorem opposite_bracket {α : B.Weight} {x y : D.L} (hx : B.HasRoot α x)
    (hy : B.HasRoot (-α) y) : ⁅y,x⁆ ∈ B.h := by
  -- The two weights cancel, so the bracket centralizes the Cartan.
  rw [← B.cartan.self_normalizing]
  apply (B.h.mem_normalizer_iff' _).mpr
  intro z hz
  let Z : B.h := ⟨z,hz⟩
  change ⁅Z.val,⁅y,x⁆⁆ ∈ B.h
  rw [leibniz_lie, hy.2 Z, hx.2 Z, LinearMap.neg_apply, smul_lie,
    lie_smul, neg_smul, neg_add_cancel]
  exact B.h.zero_mem

theorem root_line_of_triple {α : B.Weight} {e f x : D.L} {H : B.h}
    (he : B.HasRoot α e) (hf : B.HasRoot (-α) f) (t : IsSl2Triple H.val e f)
    (ht : α H = 2) (hx : B.HasRoot α x) : ∃ c : ℂ, x = c • e := by
  let Y : B.h := ⟨⁅f,x⁆, opposite_bracket hx hf⟩
  have skew (a b : D.L) : ⁅a,b⁆ = -⁅b,a⁆ := by
    exact (lie_skew _ _).symm
  have hfx : ⁅e,⁅f,x⁆⁆ = (-α Y) • e := by
    change ⁅e,Y.val⁆ = (-α Y) • e
    rw [skew e Y.val, he.2 Y, neg_smul]
  have hfe : ⁅e,⁅f,e⁆⁆ = (2 : ℂ) • e := by
    rw [skew f e, t.lie_e_f, lie_neg, skew e H.val, neg_neg, he.2 H, ht]
  -- Subtract the multiple of e with the same image under ef.
  let c : ℂ := -α Y / 2
  refine ⟨c, sub_eq_zero.mp (D.ef_two t ?_ ?_)⟩
  · rw [lie_sub, lie_smul, hx.2 H, he.2 H, ht, smul_sub,
      smul_comm c (2 : ℂ) e]
  · rw [lie_sub, lie_smul, lie_sub, lie_smul, hfx, hfe, smul_smul,
      show c * 2 = -α Y by unfold c; ring, sub_self]

end BMSZ.Counting.Continuation.AV.Flag
