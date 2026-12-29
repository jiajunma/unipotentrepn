import CombUnipotent.Theory.JAMSClassicalCoordinates

/-! # The form and its reflection on defining coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem gram_entry {f : Family} {n : ℕ} (i j : Fin n) :
    f.gram n i j = if j = i.rev then gramSign f i else 0 := by
  classical
  by_cases h : j = i.rev
  · subst j
    simp [gramSign]
  · have hcond : ¬ (i.val + j.val + 1 = n) := by
      intro hc
      apply h
      apply Fin.ext
      rw [Fin.val_rev]
      omega
    simp [gram, hcond, h]

end BMSZ.Theory.Paper.JAMS.Family
