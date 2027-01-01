import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- A section on the quotient realizes the whole column image. -/
theorem power_quotient_range (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (D : X →ₗ[ℂ] (U →ₗ[ℂ] Z)) (s : (U →ₗ[ℂ] Z) →ₗ[ℂ] X) (hs : ∀ T, D (s T) = T) : Set.range (fun x : X => powerColumn d i q (D x)) = Set.range (powerColumn d i q) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨D x, ?_⟩
    exact hx
  · rintro ⟨T, hT⟩
    refine ⟨s T, ?_⟩
    calc
      (fun x : X => powerColumn d i q (D x)) (s T) =
          powerColumn d i q (D (s T)) := rfl
      _ = powerColumn d i q T := congrArg (powerColumn d i q) (hs T)
      _ = y := hT

end BMSZ.Counting.JInduction
