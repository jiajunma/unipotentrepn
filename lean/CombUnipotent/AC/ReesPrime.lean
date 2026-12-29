import CombUnipotent.AC.ReesSubalgebra
import CombUnipotent.AC.SeparatedLevels

/-! # Prime Rees algebras of exhaustive filtrations -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (F : ℕ → Submodule k R) [SetLike.GradedMonoid F]

/-- Insert a homogeneous separator between the two leading coefficients.
Individual products of nonzero polynomials may still be zero. -/
theorem prime (hx : ∀ x : R, ∃ n, x ∈ F n) (hp : Saturation.Prime R) :
    Saturation.Prime (ring F) := by
  intro p q he
  have h : ∀ c : R, p.val.leadingCoeff * c * q.val.leadingCoeff = 0 := by
    intro c
    obtain ⟨n,hc⟩ := hx c
    have e : p.val * monomial n c * q.val = 0 :=
      congrArg Subtype.val (he (term F n ⟨c,hc⟩))
    rw [← coefficient_insertion _ _ n,e,coeff_zero]
  rcases hp _ _ h with h0|h0
  · exact Or.inl (Subtype.ext (leadingCoeff_eq_zero.mp h0))
  exact Or.inr (Subtype.ext (leadingCoeff_eq_zero.mp h0))

instance constant_graded : SetLike.GradedMonoid (fun _ : ℕ ↦ (⊤ : Submodule k R)) where
  one_mem := Submodule.mem_top
  mul_mem := by intro i j a b ha hb; exact Submodule.mem_top

theorem constant : ring (fun _ : ℕ ↦ (⊤ : Submodule k R)) = ⊤ :=
  top_unique fun _ _ _ ↦ Submodule.mem_top

theorem constant_prime (hp : Saturation.Prime R) :
    Saturation.Prime (ring (fun _ : ℕ ↦ (⊤ : Submodule k R))) :=
  prime _ (fun _ ↦ ⟨0,Submodule.mem_top⟩) hp

end BMSZ.AC.Saturation.Rees
