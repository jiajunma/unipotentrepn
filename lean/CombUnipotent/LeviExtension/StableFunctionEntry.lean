import CombUnipotent.LeviExtension.StableFunctionGenerated

/-! # Stability of each matrix entry and both parameters suffices -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (F : Submodule A (G → U))

/-- Stability of each matrix entry and both parameters suffices. -/
theorem stable_function_entry {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (u : G → S ⊗[ℂ] X) (c d : S)
    (h₁ : ∀ (l : Dual ℂ X), ∀ x ∈ F, (fun g ↦ read l (u g)) • x ∈ F)
    (h₂ : ∀ x ∈ F, Function.const G c • x ∈ F)
    (h₃ : ∀ x ∈ F, Function.const G d • x ∈ F) :
    ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F := by
  intro b x hx
  refine stable_function_generated (F := F) (Set.range (generators u c d)) ?_ b.val b.prop x hx
  intro e he
  rcases he with ⟨i, rfl⟩
  intro x hx
  rcases i with i | i
  · simpa [generators] using h₁ ((Module.finBasis ℂ X).coord i) x hx
  · cases i with
    | false =>
      have heq : generators u c d (Sum.inr false) = Function.const G d := by
        funext g
        rfl
      have h := h₃ x hx
      rw [← heq] at h
      exact h
    | true =>
      have heq : generators u c d (Sum.inr true) = Function.const G c := by
        funext g
        rfl
      have h := h₂ x hx
      rw [← heq] at h
      exact h

end BMSZ.Theory.LeviExtension.Effective
