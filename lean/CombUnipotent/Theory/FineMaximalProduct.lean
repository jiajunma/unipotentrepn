import CombUnipotent.Theory.FineMaximalRigid

/-! # The inner compact subgroup is forced by the outer block projection -/

noncomputable section

namespace BMSZ.Theory.FineMaximal
open MeasureTheory Matrix
open scoped Classical Matrix.Norms.Operator

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
open GoodUnitary (Slots)
variable {b : DualPart} (W : Subgroup (Factors b))

/-- Matrix representation on one block of the compact subgroup. -/
def block (i : Fin b.length) : W →* Matrix (Piece b i) (Piece b i) ℝ where
  toFun w := (w.val i).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_block (i : Fin b.length) : Continuous (block W i) :=
  Units.continuous_val.comp ((continuous_apply i).comp continuous_subtypeVal)

variable (h : ∀ g : Factors b, (∀ j, (g j).valᵀ = (g j).inv) → g ∈ W)
include h

theorem contains (i : Fin b.length) (U : Matrix (Piece b i) (Piece b i) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup _ ℝ) : ∃ w, block W i w = U := by
  let x : GL (Piece b i) ℝ :=
    ⟨U,Uᵀ,(mem_orthogonalGroup_iff _ _).mp hU,(mem_orthogonalGroup_iff' _ _).mp hU⟩
  let g : Factors b := Function.update 1 i x
  have hg : g ∈ W := by
    apply h
    intro j
    by_cases he : j = i
    · subst j
      rw [show g i = x from Function.update_self ..]
    · rw [show g j = 1 from Function.update_of_ne he ..]
      exact Matrix.transpose_one
  exact ⟨⟨g,hg⟩,congrArg (fun u : GL (Piece b i) ℝ ↦ u.val)
    (show g i = x from Function.update_self ..)⟩

theorem standard [CompactSpace W] : FineStage.StandardCompact W := by
  intro g
  refine ⟨fun hg i ↦ ?_,h g⟩
  have ht : (g i).val * (g i).valᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp
      (maximal (block W i) (continuous_block W i) (contains W h i) ⟨g,hg⟩)
  calc
    _ = (g i).inv * ((g i).val * (g i).valᵀ) := by
      rw [← mul_assoc,(g i).inv_val,one_mul]
    _ = _ := by rw [ht,mul_one]

omit h in
/-- For an actual block induction the inclusion of compact images
is already one of the coordinates of the quotient construction. -/
theorem from_outer {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} (D : FineMatrix.Model C G)
    (F : FineMatrix.Frame C n) (e : Fin n ≃ Slots b) [CompactSpace W]
    (hc : ∀ q : D.parabolic F e, q.val ∈ D.compact → FineRefine.blocks D F e q ∈ W) :
    FineStage.StandardCompact W := by
  apply standard
  intro g hg
  obtain ⟨q,ho,hq⟩ := FineStage.assemble g hg
  obtain ⟨k,hk⟩ := D.compactLevi_onto F e q ho
  rw [← hq,← hk]
  exact hc (FineSections.toParabolic _ _ k) k.val.property

end BMSZ.Theory.FineMaximal
