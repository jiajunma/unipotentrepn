import CombUnipotent.CountingProof.HOneAmbTrace
import CombUnipotent.CountingProof.HOneAmbSingle
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The right character of an ambient component is scaled by the number of copies. -/
theorem ambientRight_character [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (h : H) : (ambientRight φ e d (c,i)).character h = (Fintype.card C : ℂ) * (rightCell d i).character h := by
  rw [ambientRight_trace, Fintype.sum_prod_type]
  simp_rw [ambient_copy_trace φ e he d c i]
  simp [nsmul_eq_mul]

end BMSZ.Counting.Hecke
