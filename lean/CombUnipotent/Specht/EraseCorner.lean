import CombUnipotent.Specht.StripSums

/-! # Removing a corner from any nonempty diagram -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

theorem previous_nonempty (h : 0 < Q.card) : (previous Q).Nonempty := by
  obtain ⟨c,hc,hm⟩ := exists_maximal (card_pos.mp (show 0 < #Q.cells from h))
  let P : YoungDiagram := {
    cells := Q.cells.erase c
    isLowerSet := by
      intro y x hxy hx
      obtain ⟨hne,hy⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨by
        intro hxc
        subst x
        exact hne (le_antisymm (hm hy hxy) hxy),Q.isLowerSet hxy hy⟩ }
  refine ⟨P,mem_previous.mpr ⟨card_erase_add_one hc, horizontal_cells.mpr ⟨erase_subset _ _,?_⟩⟩⟩
  intro x hx hnx y hy hny _
  have e : x = c := by_contra fun he ↦ hnx (mem_erase.mpr ⟨he,hx⟩)
  exact e.trans (by_contra fun he ↦ hny (mem_erase.mpr ⟨Ne.symm he,hy⟩))

end BMSZ.Counting.Pieri
