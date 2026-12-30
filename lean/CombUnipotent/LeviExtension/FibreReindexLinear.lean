import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Restriction along an injective linear map is surjective on linear forms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- Restriction along an injective linear map is surjective on linear forms. -/
theorem fibre_reindex_linear (j : M →ₗ[Ω] Z) (hj : Function.Injective j) :
    Function.Surjective (fun l : Dual Ω Z ↦ l.comp j) := by
  intro b
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨b.comp p, ?_⟩
  ext x
  change b (p (j x)) = b x
  have hx : p (j x) = x := by
    have h := congrArg (fun f : M →ₗ[Ω] M => f x) hp
    simpa using h
  exact congrArg (fun y => b y) hx

end BMSZ.Theory.LeviExtension.Effective
