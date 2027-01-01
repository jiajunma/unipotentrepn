import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- A split inclusion of a positive dimensional source gives the dimension bound. -/
theorem block_target_dimension [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z]
    (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (ha : q.comp a = LinearMap.id)
    (hu : 0 < finrank ℂ U) :
    finrank ℂ U ≤ finrank ℂ Z ∧ 0 < finrank ℂ Z := by
  have hleft : Function.LeftInverse q a := by
    intro x
    simpa using LinearMap.congr_fun ha x
  have hinj : Function.Injective a := hleft.injective
  have hdim : finrank ℂ U ≤ finrank ℂ Z :=
    LinearMap.finrank_le_finrank_of_injective hinj
  exact ⟨hdim, lt_of_lt_of_le hu hdim⟩

end BMSZ.Counting.JInduction
