import CombUnipotent.Cartans.RealParameterTwist

/-! # Restriction to an affine sublattice in Counting, Lemma 4.4 -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines
variable {t s r : ℕ} {A L M : Type} [AddMonoid L] [AddMonoid M]
  {ξ ψ : L →+ (Axes t s r A → ℤ)} {w v : Axes t s r A → ℤ}

theorem twice_add (a b : Axes t s r A → ℤ) : twice (a+b) = twice a + twice b := by
  ext
  simp [twice, mul_add]

theorem twice_neg (a : Axes t s r A → ℤ) : twice (-a) = -twice a := by
  ext
  simp [twice]

namespace Gamma

variable [Fintype A] (a : L) (j : M →+ L)

/-- The subcoset is based at any translate of the large coset's base point. -/
def restrict (γ : Gamma ξ w) : Gamma (ξ.comp j) (w + twice (ξ a)) where
  atWeight μ := γ.atWeight (a + j μ)
  translated μ β := by rw [map_add, ← add_assoc, γ.translated]; rfl
  differential μ := by
    simpa only [map_add, twice_add, add_assoc, AddMonoidHom.comp_apply] using
      γ.differential (a + j μ)

theorem restrict_zero (γ : Gamma ξ w) :
    (restrict a j γ).atWeight 0 = γ.atWeight a := by simp [restrict]

def prolong (δ : Gamma (ξ.comp j) (w + twice (ξ a))) : Gamma ξ w :=
  extend ξ (δ.atWeight 0 * algebraic (-(ξ a)))
    (by simpa only [twice_neg, add_neg_cancel_right] using δ.base_diff.translate (-(ξ a)))

theorem prolong_restrict (γ : Gamma ξ w) : prolong a j (restrict a j γ) = γ := by
  apply ext
  rw [prolong, extend_zero, restrict_zero, translate_base γ a, mul_assoc, ← algebraic_add,
    add_neg_cancel, algebraic_zero, mul_one]

theorem restrict_prolong (δ : Gamma (ξ.comp j) (w + twice (ξ a))) :
    restrict a j (prolong a j δ) = δ := by
  apply ext
  rw [restrict_zero, translate_base, prolong, extend_zero, mul_assoc, ← algebraic_add,
    neg_add_cancel, algebraic_zero, mul_one]

def restriction (ξ : L →+ (Axes t s r A → ℤ)) (w : Axes t s r A → ℤ) :
    Gamma ξ w ≃ Gamma (ξ.comp j) (w + twice (ξ a)) :=
  ⟨restrict a j, prolong a j, prolong_restrict a j, restrict_prolong a j⟩

theorem restriction_apply (γ : Gamma ξ w) (μ : M) :
    (restriction a j ξ w γ).atWeight μ = γ.atWeight (a + j μ) := rfl

theorem split_restriction (γ : Gamma ξ w) (u : A → ℤˣ) :
    (restriction a j ξ w γ).split u =
      γ.split u * ∏ i, ((u i).val : ℂ) ^ ξ a (.inr (.inr i)) := by
  change (restrict a j γ).atWeight 0 _ = _
  rw [restrict_zero, translate_base, MonoidHom.mul_apply, algebraic_signs]
  rfl

end Gamma

end BMSZ.Counting.RealTorus
