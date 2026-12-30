import CombUnipotent.AC.ReesRankMultiple

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {R : Type} [CommRing R] {J : Type} [Fintype J]
    (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (I : Ideal R)

/-- A common exponent that kills the factors kills the product. -/
theorem power_product_zero {n : ℕ} (h : ∀ j, power (M j) I n = ⊥) :
    power (∀ j, M j) I n = ⊥ := by
  change multiple (∀ j, M j) (I ^ n) = ⊥
  rw [multiple_product M (I ^ n)]
  have h' : ∀ j, multiple (M j) (I ^ n) = ⊥ := fun j => h j
  simp only [h', Submodule.pi_univ_bot]

end BMSZ.AC.Rees
