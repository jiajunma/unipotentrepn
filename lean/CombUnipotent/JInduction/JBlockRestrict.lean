import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Evaluate the restriction at one coordinate. -/
theorem blockRestrict_apply (S : Representation ℂ G Z) (d : C → G) (q : Z →ₗ[ℂ] U) (s : ℂ) (T : U →ₗ[ℂ] Z) (c : C) (x : U) :
    blockRestrict S d q s T c x = s • q (S (d c)⁻¹ (T x)) := by
  change (s • (q.comp (S (d c)⁻¹)).comp T) x = _
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]

end BMSZ.Counting.JInduction
