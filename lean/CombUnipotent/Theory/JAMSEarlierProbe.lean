import CombUnipotent.Theory.JAMSSlotRepresentatives
import CombUnipotent.Theory.JAMSSlotProbes

/-! # Vanishing of the earlier coordinate at later positions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slotProbe_later {f : Family} {n : ℕ} {i k l : Fin n} (hl : (k,l) ∈ classicalSlots f n) (hik
    : i < k) :
    slotProbe i k - slotProbe i l = 0 := by
  obtain ⟨hkl, hlkr, -⟩ := slot_bounds hl
  have hkri : k.rev < i.rev := Fin.rev_lt_rev.mpr hik
  have hki : k < i.rev := lt_trans (lt_of_lt_of_le hkl hlkr) hkri
  have hli : l < i.rev := lt_of_le_of_lt hlkr hkri
  simpa [slotProbe_interior hik hki, slotProbe_interior (lt_trans hik hkl) hli]

theorem diagonal_coordinates {f : Family} {n : ℕ} (d : Fin n → ℂ) (hd : ∀ a, d a.rev = -d a) :
    ∃ H : matrixDiagonal f n, ∀ a, H.val.val a a = d a := by
  let x : f.Lie n := ⟨Matrix.diagonal d, diagonal_skew_of_rev hd⟩
  have hx : x ∈ matrixDiagonal f n := by
    change (Matrix.diagonal d).IsDiag
    exact Matrix.isDiag_diagonal d
  refine ⟨⟨x, hx⟩, ?_⟩
  intro a
  change Matrix.diagonal d a a = d a
  simp

end BMSZ.Theory.Paper.JAMS.Family
