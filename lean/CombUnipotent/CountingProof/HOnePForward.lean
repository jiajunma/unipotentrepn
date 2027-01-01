import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- A path includes the target span in the source span. -/
theorem principalSpan_of_reach [Fintype W] (d : Basis W ℂ (W → ℂ)) (i j : W)
    (h : Wall.reach (doubleAction W) d i j) :
    principalSpan d j ≤ principalSpan d i := by
  intro u hu
  rw [principalSpan] at hu ⊢
  rw [Wall.in_basal] at hu ⊢
  intro k hk
  exact h.trans (hu k hk)

end BMSZ.Counting.Hecke
