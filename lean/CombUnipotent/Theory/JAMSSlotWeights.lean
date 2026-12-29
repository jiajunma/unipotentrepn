import CombUnipotent.Theory.JAMSRootSupport
import CombUnipotent.Theory.JAMSSlotSeparation
import CombUnipotent.Theory.JAMSSlotWitness
import CombUnipotent.Theory.JAMSEntryRepresentative
import CombUnipotent.Theory.JAMSReflectedRows
import CombUnipotent.Theory.JAMSUpperEntries

/-! # Diagonal weights of reflected pairs and strict position of a root entry -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module
open scoped Classical

theorem entryWeight_reflected {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    entryWeight f j.rev i.rev = entryWeight f i j := by
  apply LinearMap.ext
  intro H
  exact slot_difference_rev (fun a => H.val.val a a) (classical_diagonal_rev hc H.val) i j

theorem slot_weights_inj {f : Family} {n : ℕ} :
    Set.InjOn (fun p : Fin n × Fin n ↦ entryWeight f p.1 p.2) (↑(classicalSlots f n) : Set (Fin
      n × Fin n)) := by
  rintro ⟨i, j⟩ hi ⟨k, l⟩ hk h
  change entryWeight f i j = entryWeight f k l at h
  exact slot_separation hi hk (fun H ↦ DFunLike.congr_fun h H)

theorem positive_entry_strict {f : Family} {n : ℕ} {x : f.Lie n} (hu : x ∈ matrixUpper f n) {i j :
    Fin n} (hne : x.val i j ≠ 0) (hw : entryWeight f i j ≠ 0) :
    i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · subst j
    exact (hw (entryWeight_zero i)).elim
  · exact (hne ((upper_iff_entries x).mp hu i j h)).elim

end BMSZ.Theory.Paper.JAMS.Family
