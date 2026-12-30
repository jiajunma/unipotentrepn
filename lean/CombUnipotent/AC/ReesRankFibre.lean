import CombUnipotent.Analysis.StarGenerationRanks
import CombUnipotent.AC.ReesRankPower
import CombUnipotent.AC.ReesRankQuotient

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {J : Type} [Fintype J]
    (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module (Poly V) (M j)]
    (I : Ideal (Poly V)) (x : Module.End ℂ V)

/-- Point fibres of ideal powers commute with finite products. -/
theorem power_fibre_product (n : ℕ) :
    Nonempty
      (Fibre (power (∀ j, M j) I n) x ≃ₗ[Poly V]
        (∀ j, Fibre (power (M j) I n) x)) := by
  obtain ⟨e₁⟩ := power_product_equiv M I n
  obtain ⟨e₂⟩ := quotient_product_equiv
    (fun j => ↥(power (M j) I n)) (point x).asIdeal
  exact ⟨(OrbitRanks.modEquiv e₁ (point x).asIdeal).trans e₂⟩

end BMSZ.AC.Rees
