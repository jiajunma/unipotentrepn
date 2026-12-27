import CombUnipotent.Theory.FineSectionsScalar

/-! # Smooth compact sections suffice for the principal quotient of the real blocks -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

open GLPrincipal
open GLUnitary (FromCharacter line)
open Counting Counting.BlockSigns Orbit
variable {b : DualPart} {xs : DualPart} {s : Analysis.Kind}

theorem upper_closed (b : DualPart) : IsClosed (upper b : Set (Factors b)) := by
  have he : (upper b : Set (Factors b)) = ⋂ j : Fin b.length,
      ⋂ i : GLUnitary.Piece b j, ⋂ l : GLUnitary.Piece b j, ⋂ (_ : l < i),
        {g : Factors b | (g j).val i l = 0} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h j _ _ hi ↦ h j hi,fun h j _ _ hi ↦ h j _ _ hi⟩
  rw [he]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun i ↦
    isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((Units.continuous_val.comp (continuous_apply j)).matrix_elem i l)
    continuous_const

theorem modulus_continuous (b : DualPart) : Continuous (GLPrincipal.modulus (b := b)) := by
  unfold GLPrincipal.modulus rootProduct
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro l _
  by_cases h : i < l
  · simp only [h,ite_true]
    exact ((diagonal_continuous _).div₀ (diagonal_continuous _)
      (fun g ↦ diagonal_ne g _)).abs
  · simp only [h,ite_false]
    exact continuous_const

/-- Closedness of the product Borel gives compactness of the
intersection for any compact subgroup of the factors. -/
theorem inf_compact (K : Subgroup (Factors b)) [CompactSpace K] :
    CompactSpace ↥(upper b ⊓ K : Subgroup (Factors b)) :=
  isCompact_iff_compactSpace.mp
    ((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).inter_left (upper_closed b))

/-- The small-group principal projection of Proposition 9.3 follows
from the standard smooth section model and its real Jacobian formula. -/
theorem projection (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {Y : Action (Factors (bad xs s))}
    (M : FromCharacter (upper (bad xs s)) (splitCharacter h a) Y)
    (hδ : ∀ g, M.split.δ g = GLPrincipal.modulus g) (hs : Smooth M) :
    Y.Quotient (line (signs (hb := h.gl_sorted) (underlying _ s a))) := by
  have := inf_compact (splitData h a M hδ).model.K
  have hd : Continuous M.split.δ := (funext hδ).symm ▸ modulus_continuous _
  exact split_quotient h a M hδ (principal_full (splitData h a M hδ) hs hd)

end BMSZ.Theory.FineSections
