import CombUnipotent.Theory.GenuineCartanRotation

/-! # Comparison with actual conjugation in a symplectic cover -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (symplectic)
variable {n : ℕ} {G : Type} [Group G] {K : Subgroup G} {g : SignedPerm (Fin n)}

/-- Coordinates on the pullback of the ordinary diagonal torus.
The last condition concerns only the inverse image of the compact signs.
No formulas for the real normalizer enter this definition. -/
structure Presentation (K : Subgroup G) (n : ℕ) where
  matrix : G →* (symplectic n).realGroup
  onto : Function.Surjective matrix
  maximal : ∀ w, (matrix w).val ∈ (symplectic n).compactGroup → w ∈ K
  includeH : group n →* G
  injective : Function.Injective includeH
  projects : ∀ t, matrix (includeH t) = axis n (torus n t)
  preimage : ∀ v a, matrix v = axis n a → ∃ t, includeH t = v
  line : K →* ℂ
  compatible : CompactLine includeH line

namespace Presentation
variable (M : Presentation K n)

theorem action {w : K} (hw : ∀ a, M.matrix w.val * axis n a =
    axis n (pull g a) * M.matrix w.val) (t : group n) :
    w.val * M.includeH t = M.includeH (change g t) * w.val := by
  refine actual M.compatible ?_ t
  intro u
  have he : M.matrix (w.val * M.includeH u * w.val⁻¹) =
      axis n (pull g (torus n u)) := by
    rw [map_mul,map_mul,map_inv,M.projects,hw,mul_inv_cancel_right]
  obtain ⟨v,hv⟩ := M.preimage _ _ he
  exact ⟨v,by rw [hv,inv_mul_cancel_right],
    injective_axis ((M.projects v).symm.trans ((congrArg M.matrix hv).trans he))⟩

theorem realizes (g : SignedPerm (Fin n)) :
    ∃ w : K, ∀ t, w.val * M.includeH t = M.includeH (change g t) * w.val := by
  obtain ⟨v,hv⟩ := M.onto ⟨(compact g).val,(compact g).property.1⟩
  refine ⟨⟨v,M.maximal _ (by rw [hv]; exact (compact g).property)⟩, M.action ?_⟩
  intro a
  dsimp only
  rw [hv]
  exact rotates g a

end Presentation

end BMSZ.Theory.GenuineCartan
