import CombUnipotent.Theory.JAMSEarlierProbe

/-! # Separation of the canonical pairs by actual diagonal entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slot_separation {f : Family} {n : ℕ} {i j k l : Fin n} (hi : (i,j) ∈ classicalSlots f n)
    (hk : (k,l) ∈ classicalSlots f n) (he : ∀ H : matrixDiagonal f n, H.val.val i i - H.val.val j j
    = H.val.val k k - H.val.val l l) :
    (i,j) = (k,l) := by
  rcases lt_trichotomy i k with hik | hik | hki
  · exfalso
    obtain ⟨H, hd⟩ := diagonal_coordinates (f := f) (slotProbe i) (slotProbe_rev i)
    have h := he H
    rw [hd i, hd j, hd k, hd l, slotProbe_later hk hik] at h
    exact slotProbe_detects hi h
  · subst k
    have hjl : j = l := slot_column_unique he
    subst l
    rfl
  · exfalso
    obtain ⟨H, hd⟩ := diagonal_coordinates (f := f) (slotProbe k) (slotProbe_rev k)
    have h := (he H).symm
    rw [hd k, hd l, hd i, hd j, slotProbe_later hi hki] at h
    exact slotProbe_detects hk h

end BMSZ.Theory.Paper.JAMS.Family
