import CombUnipotent.AC.ReesChains
import CombUnipotent.AC.ReesStabilization
import CombUnipotent.AC.ReesIntersection

/-! # Endpoints of the filtrations in the common fibre and intersection term
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

/-- Increasing filtration above the sum of the parameter images. -/
def up (n : ℕ) : Submodule R M := f.range ⊔ I.comap (f ^ n)

/-- Decreasing filtration inside the intersection, modulo the product. -/
def down (n : ℕ) : Submodule R M := I.map f ⊔ (I ⊓ (f ^ (n+1)).range)

theorem up_mono (h : ∀ x ∈ I, f x ∈ I) : Monotone (up f I) :=
  fun _ _ hmn ↦ sup_le_sup_left (preimages_mono f I h hmn) _

theorem down_anti : Antitone (down f I) :=
  fun _ _ hmn ↦ sup_le_sup_left (powers_antitone f I hmn) _

theorem up_zero : up f I 0 = f.range ⊔ I := by
  rw [up, pow_zero]
  rfl

theorem down_zero (h : ∀ x ∈ I, f x ∈ I) : down f I 0 = f.range ⊓ I := by
  rw [down, zero_add, pow_one, inf_comm]
  apply sup_eq_right.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, rfl⟩, h _ hx⟩

theorem cuts_end [IsNoetherian R M] (h : ∀ x ∈ I, f x ∈ I) :
    ∃ n, up f I n = f.range ⊔ saturation f I ∧ down f I n = I.map f := by
  obtain ⟨n, e, he⟩ := preimages_full f I (preimages_mono f I h)
  exact ⟨n, by rw [up, e], sup_eq_left.mpr (late_intersection f I n he)⟩

end BMSZ.AC.Rees
