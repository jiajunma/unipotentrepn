import CombUnipotent.Annihilator.GeneralizedLine
import CombUnipotent.Annihilator.BorelSign
import CombUnipotent.Annihilator.NegativeWords

/-! # The Borel and the specified negative generators span the Lie algebra -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


open LieAlgebra LieModule
attribute [local instance] BMSZ.Counting.Continuation.AV.Flag.cartan

theorem positive_in_borel (a : R.positive) {x : D.L}
    (hx : x ∈ rootSpace B.h (⇑a.val)) : x ∈ B.b := by
  obtain ⟨e,f,he,hf,t⟩ := R.triple a
  obtain ⟨u,hu⟩ := generalized_line he hf t (R.pair _ a.prop) hx
  obtain ⟨_,y,hy,hy'⟩ := (R.complete _).mp a.prop
  obtain ⟨c,rfl⟩ := R.root_line a hy' he
  rw [hu]
  exact B.b.smul_mem _ (B.b.smul_mem _ hy)

theorem negative_line (a : R.positive) {x : D.L}
    (hx : x ∈ rootSpace B.h (⇑(-a.val))) : ∃ c : ℂ, x = c • R.negative a := by
  obtain ⟨e,f,he,hf,t⟩ := R.triple a
  have he' : B.HasRoot (- -a.val) e := by rwa [neg_neg]
  have ht : (-a.val) (-R.coroot a.val) = 2 := by
    rw [LinearMap.neg_apply, map_neg, neg_neg, R.pair _ a.prop]
  obtain ⟨u,rfl⟩ := generalized_line (H := -R.coroot a.val) hf he' t.symm ht hx
  obtain ⟨v,hv⟩ := root_line_of_triple (H := -R.coroot a.val) hf he' t.symm ht
    (R.negative_root a)
  have hn : v ≠ 0 := fun h ↦ (R.negative_root a).1 (by rw [hv,h,zero_smul])
  exact ⟨u / v, by rw [hv,smul_smul,div_mul_cancel₀ _ hn]⟩

theorem triangular_span :
    B.b.toSubmodule ⊔ Submodule.span ℂ (Set.range R.negative) = ⊤ := by
  apply top_unique
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ B.h D.L)]
  apply iSup_le
  intro χ x hx
  let α : B.Weight := χ.toLinear ℂ B.h D.L
  change x ∈ rootSpace B.h (⇑α) at hx
  by_cases ha : α = 0
  · rw [ha,show (⇑(0 : B.Weight) : B.h → ℂ) = 0 from rfl,rootSpace_zero_eq] at hx
    exact Submodule.mem_sup_left (B.le hx)
  obtain ⟨y,hy,he⟩ := exists_forall_lie_eq_smul ℂ B.h D.L χ
  rcases B.positive_or_neg_of_hasRoot ha ⟨hy,he⟩ with h|h
  · exact Submodule.mem_sup_left (R.positive_in_borel ⟨α,(R.complete _).mpr h⟩ hx)
  let a : R.positive := ⟨-α,(R.complete _).mpr h⟩
  obtain ⟨v,hv⟩ := R.negative_line a (x := x)
    (by rw [show -a.val = α from neg_neg α]; exact hx)
  rw [hv]
  exact Submodule.mem_sup_right (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self a)))

end Flag.Roots
end BMSZ.Counting.Continuation.AV
