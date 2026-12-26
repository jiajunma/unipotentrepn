import CombUnipotent.JInduction.Central
import Mathlib.RepresentationTheory.Coinvariants

/-! # The dual of the coinvariants and the stabilizer test -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/-- Invariant functionals are exactly the linear forms on the coinvariants. -/
def coinvDual (ρ : Representation ℂ H V) :
    (ρ.Coinvariants →ₗ[ℂ] ℂ) ≃ₗ[ℂ] ρ.IntertwiningMap (characterLine 1) where
  toFun f := ⟨f ∘ₗ Coinvariants.mk ρ, fun g ↦ by
    ext v
    change f (Coinvariants.mk ρ (ρ g v)) = (1 : ℂ) * f (Coinvariants.mk ρ v)
    rw [Coinvariants.mk_self_apply, one_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Coinvariants.lift ρ f.toLinearMap fun g ↦ by
    ext v
    change f (ρ g v) = f v
    rw [IntertwiningMap.isIntertwining ρ _ f]
    exact one_mul _
  left_inv _ := Coinvariants.hom_ext rfl
  right_inv _ := IntertwiningMap.ext rfl

/-- Finite-group part of the second assertion of Proposition 5.1. -/
theorem coinv_rank [Finite H] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (φ : H →* G) :
    finrank ℂ (Coinvariants (ρ.comp φ)) = inducedMultiplicity φ 1 ρ := by
  rw [inducedMultiplicity_eq, ← (characterEquiv 1 (ρ.comp φ)).finrank_eq,
    hom_symm, ← (coinvDual (ρ.comp φ)).finrank_eq, finrank_linearMap, finrank_self, mul_one]

end BMSZ.Counting.Continuation
