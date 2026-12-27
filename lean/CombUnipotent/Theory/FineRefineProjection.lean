import CombUnipotent.Theory.FineRefineFlag

/-! # From the nested complete flag to the projection in sorted sign order -/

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

/-- Actual intersection inside the original maximal compact. -/
abbrev intersection := (minimal D F e).comap D.compact.subtype

/-- The compact intersection of the complete flag sits in that of
the block flag. -/
def into : intersection D F e →* (D.parabolic F e).comap D.compact.subtype :=
  Subgroup.inclusion (Subgroup.comap_mono (le D F e))

def compactBlocks := (D.compactLevi F e).comp (into D F e)

theorem compact_orth (h : intersection D F e) :
    FineExterior.Orth (compactBlocks D F e h) :=
  D.compactLevi_orth F e (into D F e h)

theorem compact_thin (h : intersection D F e) : Thin (compactBlocks D F e h) :=
  (mem_minimal D F e (FineSections.toParabolic _ _ (into D F e h))).mp h.property

theorem compact_onto (q : standard b ℝ) (ho : FineExterior.Orth q) (ht : Thin q) :
    ∃ h, compactBlocks D F e h = q := by
  obtain ⟨k,hk⟩ := D.compactLevi_onto F e q ho
  have hm : k.val.val ∈ minimal D F e :=
    (mem_minimal D F e (FineSections.toParabolic _ _ k)).mpr
      (show Thin (D.compactLevi F e k) from hk.symm ▸ ht)
  exact ⟨⟨k.val,hm⟩,hk⟩

variable (f : Slots b ≃ Fin n)

/-- Within the compact intersection only, reindex the diagonal by
the numbering appearing in the split Cartan parameter. -/
def sortedBlocks : intersection D F e →* standard (ones n) ℝ where
  toFun h := reorder (f.trans (index n)) (compactBlocks D F e h)
    (compact_orth D F e h) (compact_thin D F e h)
  map_one' := Subtype.ext (map_one ((reindex (f.trans (index n))).toMonoidHom.comp
    ((standard b ℝ).subtype.comp (compactBlocks D F e))))
  map_mul' _ _ := Subtype.ext (map_mul ((reindex (f.trans (index n))).toMonoidHom.comp
    ((standard b ℝ).subtype.comp (compactBlocks D F e))) _ _)

theorem sorted_onto (q : standard (ones n) ℝ) (ho : FineExterior.Orth q) :
    ∃ h, sortedBlocks D F e f h = q := by
  let a := f.trans (index n)
  obtain ⟨h,hh⟩ := compact_onto D F e (reorder a.symm q ho (singleton_thin q))
    (reorder_orth _ _ _) (reorder_thin _ _ _)
  refine ⟨h,Subtype.ext (Units.ext ?_)⟩
  ext i j
  change (reindex a (compactBlocks D F e h).val).val i j = q.val.val i j
  rw [hh,reindex_entry]
  change (reindex a.symm q.val).val _ _ = _
  rw [reindex_entry,Equiv.symm_symm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- The original complete flag remains nested. Sorting the compact
coordinates does not replace it by a possibly different flag. -/
def projection : FineExterior.Projection (e.trans (f.trans (index n)))
    (intersection D F e).subtype (D.rho F) where
  q := sortedBlocks D F e f
  orth h := reorder_orth _ (compact_orth D F e h) (compact_thin D F e h)
  onto := sorted_onto D F e f
  matrix h := ((D.projection F e).matrix (into D F e h)).trans
    (reorder_projected (f.trans (index n)) e _ (compact_orth D F e h)
      (compact_thin D F e h)).symm

end BMSZ.Theory.FineRefine
