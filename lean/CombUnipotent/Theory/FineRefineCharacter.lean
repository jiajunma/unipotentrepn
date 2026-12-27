import CombUnipotent.Theory.FineRefineProjection

/-! # Compatibility of the block principal-series character with the refined flag -/

noncomputable section

namespace BMSZ.Theory.FineRefine
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece project)
open GLPrincipal (upper)
open Counting Counting.BlockSigns FineMatrix FineCartan
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)
variable (f : Slots b ≃ Fin n)

/-- The entry of the sorted singleton matrix is the corresponding
entry of the product of real upper triangular groups. -/
theorem sorted_entry (k : intersection D F e) (t : Slots b) :
    (sortedBlocks D F e f k).val.val (index n (f t)) (index n (f t)) =
      GLPrincipal.diagonal (factors D F e (FineSections.toParabolic _ _ k)) t := by
  let u := f.trans (index n)
  let q := compactBlocks D F e k
  change (reindex u q.val).val (u t) (u t) = q.val.val t t
  rw [reindex_entry,Equiv.symm_apply_apply]

/-- Any parameter has the same value on both compact presentations. -/
theorem sorted_character (x : Param (Fin n)) (k : intersection D F e) :
    character x (sortedBlocks D F e f k) =
      GLPrincipal.character x f (factors D F e (FineSections.toParabolic _ _ k)) := by
  rw [character_formula,← f.prod_comp]
  simp only [sorted_entry]
  rfl

/-- In particular the real exponent disappears at the compact
intersection of the actual nested flags. -/
theorem restriction {l : ℕ} (x : Param (Fin n))
    (hx : ∀ t : Slots (ones n), x.δ ((index n).symm t) = (paint n l).sign t.1)
    (k : intersection D F e) :
    GLPrincipal.character x f (factors D F e (FineSections.toParabolic _ _ k)) =
      GLUnitary.realCharacter (paint n l) ((projection D F e f).q k) :=
  (sorted_character D F e f x k).symm.trans (FineCartan.restriction hx ((projection D F e f).orth k))

variable {xs : DualPart} {s : Analysis.Kind} (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s) (Y : Frame C (nb xs s))
    (u : Fin (nb xs s) ≃ Slots (bad xs s))

/-- The actual normalized inducing parameter obtained by composing
the product Borel with the classical parabolic. -/
def split := (GLPrincipal.splitCharacter h a).comp (factors D Y u)

theorem split_formula (g : minimal D Y u) :
    split D h a Y u g =
      (Real.sqrt (GLPrincipal.modulus (factors D Y u g)) : ℂ) *
      D.signs Y u (hb := h.gl_sorted) (underlying _ s a) (inclusion D Y u g) :=
  GLPrincipal.character_parameter (hb := h.gl_sorted) (underlying _ s a) (numbering h a)
    (factors D Y u g)

theorem split_restriction (k : intersection D Y u) :
    split D h a Y u (FineSections.toParabolic _ _ k) =
      GLUnitary.realCharacter (paint _ (rank h a)) ((projection D Y u (numbering h a)).q k) :=
  restriction D Y u (numbering h a) (splitParam h a) (ordered_sign h a) k

theorem split_continuous [TopologicalSpace G] [IsTopologicalGroup G] (hc : D.Coefficients) :
    Continuous (split D h a Y u) :=
  (GLPrincipal.character_continuous _ _).comp (factors_continuous D Y u hc)

end BMSZ.Theory.FineRefine
