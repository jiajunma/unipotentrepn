import CombUnipotent.Theory.JAMSSlotMatrices

/-! # Separation on reflected test diagonals -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slotProbe_interior {n : ℕ} {i a : Fin n} (h : i < a) (h' : a < i.rev) :
    slotProbe i a = 0 := by
  simp [slotProbe, h.ne', h'.ne]

theorem slotProbe_detects {f : Family} {n : ℕ} {i j : Fin n} (h : (i,j) ∈ classicalSlots f n)  :
    slotProbe i i - slotProbe i j ≠ 0 := by
  obtain ⟨hij, hj | ⟨_, rfl⟩⟩ := (mem_classicalSlots i j).mp h
  · have hi := lt_trans hij hj
    norm_num [slotProbe, hi.ne, hij.ne', hj.ne]
  · norm_num [slotProbe, hij.ne, hij.ne']

theorem slot_column_unique {f : Family} {n : ℕ} {i j l : Fin n} (he : ∀ H : matrixDiagonal f n,
    H.val.val i i - H.val.val j j = H.val.val i i - H.val.val l l) :
    j = l := by
  apply regular_diagonal_injective f n
  have h := he ⟨regularDiagonal f n, regular_mem_diagonal f n⟩
  change (regularDiagonal f n).val i i - (regularDiagonal f n).val j j =
    (regularDiagonal f n).val i i - (regularDiagonal f n).val l l at h
  exact sub_right_inj.mp h

end BMSZ.Theory.Paper.JAMS.Family
