import CombUnipotent.Cartans.BComparison

/-! # Matching two frames with the same color counts -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum

namespace Frame

variable {T A S R I J B G U V : Type} {e : B ⊕ G ≃ Axes T A S R}
  {f : U ⊕ V ≃ Axes I J S R}

abbrev transport (b : B ≃ U) (c : G ≃ V) :=
  (signedCongr b).prodCongr (signedCongr c)

variable (e f) (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)

def adjust : SignedPerm (Axes I J S R) :=
  permute (f.symm.trans ((Equiv.sumCongr b c).symm.trans (e.trans (axisMap S R p q))))

theorem adjust_apply (i : B ⊕ G) :
    (adjust e f p q b c).π (f (Equiv.sumCongr b c i)) = axisMap S R p q (e i) := by
  simp [adjust]

theorem adjust_square (w : IntegralWeyl B G) :
    adjust e f p q b c * block f (transport b c w) =
      rename (axisMap S R p q) (block e w) * adjust e f p q b c := by
  have hw : transport b c w = (rename b w.1,rename c w.2) := rfl
  rw [hw]
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨k,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := (Equiv.sumCongr b c).surjective k
    rw [mul_perm,mul_perm,Perm.mul_apply,Perm.mul_apply,adjust_apply,rename_perm]
    rcases j with j|j
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, block_left, rename_perm]
      exact adjust_apply e f p q b c (inl (w.1.π j))
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, block_right, rename_perm]
      exact adjust_apply e f p q b c (inr (w.2.π j))
  · obtain ⟨k,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := (Equiv.sumCongr b c).surjective k
    rw [mul_sign,mul_sign,adjust_apply,rename_sign]
    rcases j with j|j <;> simp [adjust]

variable {e f} (v : Frame e) (z : Frame f) (d : RealWeyl I J S R)

/-- Match the two identifications after the real coordinate change.
The resulting abstract transition preserves both integral blocks. -/
theorem match_exists (h : d • v.data.reindex p.symm q.symm = z.data) :
    ∃ u : IntegralWeyl U V, z.chart * block f u =
      realIncl d * rename (axisMap S R p q) v.chart * adjust e f p q b c := by
  let M := realIncl d * rename (axisMap S R p q) v.chart * adjust e f p q b c
  have hm (i : B ⊕ G) : z.data.goodAt (M.π (f (Equiv.sumCongr b c i))) = i.isRight := by
    unfold M
    rw [mul_perm,mul_perm,Perm.mul_apply,Perm.mul_apply,adjust_apply,rename_perm,← h,
      Assignment.goodAt_image,Assignment.reindex_goodAt,v.compatible]
  have hf : Wreath.Fixes (coloring f) (z.chart⁻¹ * M).π := by
    intro i
    obtain ⟨k,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := (Equiv.sumCongr b c).surjective k
    obtain ⟨l,hl⟩ := f.surjective (z.chart.π.symm (M.π (f (Equiv.sumCongr b c j))))
    change coloring f (z.chart.π.symm (M.π (f (Equiv.sumCongr b c j)))) = _
    rw [← hl,coloring_apply,coloring_apply,← z.compatible,hl,apply_symm_apply,hm]
    cases j <;> rfl
  obtain ⟨u,hu⟩ := (block_range _ _).mpr hf
  exact ⟨u,by rw [hu,mul_inv_cancel_left]⟩

end Frame

end BMSZ.Counting.CartanB
