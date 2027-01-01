import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- A split row and an inclusion cancel the two outer factors. -/
theorem power_column_cancel (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u) (T : U →ₗ[ℂ] Z) (M : U →ₗ[ℂ] Z) (h : i.comp (T.comp q) = i.comp (M.comp q)) : T = M := by
  apply LinearMap.ext
  intro u
  apply hi
  simpa only [LinearMap.comp_apply, hf u] using LinearMap.congr_fun h (f u)

end BMSZ.Counting.JInduction
