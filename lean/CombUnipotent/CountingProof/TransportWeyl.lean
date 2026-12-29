import CombUnipotent.CountingProof.WeylCharacters
import CombUnipotent.Specht.RenameLabel

/-! # All four Weyl groups are preserved by reindexing
-/

noncomputable section

namespace BMSZ.Counting.Roots
open Module

open SignedPerm Wreath
open scoped Classical

theorem rename_weyl {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (t : Dynkin) (g : SignedPerm I) (hg : g ∈ weyl I t) :
  rename e g ∈ weyl J t := by
  cases t with
  | A =>
    rcases hg with ⟨π, rfl⟩
    exact ⟨e.permCongr π, SignedPerm.ext rfl rfl⟩
  | B => exact Subgroup.mem_top _
  | C => exact Subgroup.mem_top _
  | D => exact mem_even.mpr ((parity_rename e g).trans (mem_even.mp hg))

end BMSZ.Counting.Roots
