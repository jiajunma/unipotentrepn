import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalProper
import CombUnipotent.LeviExtension.SlicePrincipalSame
import CombUnipotent.LeviExtension.SlicePrincipalProduct

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- Maximality among the nonempty opens implies primality. -/
theorem slice_principal_prime
    (χ : X → A →+* ℂ)
    (s : A)
    (h : ∃ x : X, χ x s ≠ 0)
    (hm : ∀ r : A, (∃ x : X, χ x r ≠ 0) → ¬principalEquations χ s < principalEquations χ r) :
    (principalEquations χ s).IsPrime := by
  refine ⟨slice_principal_proper χ s h, ?_⟩
  intro f g hfg
  by_cases hf : f ∈ principalEquations χ s
  · exact Or.inl hf
  · right
    have hg := slice_principal_product χ s f g hfg
    have heq := slice_principal_same χ s hm f hf
    rw [← heq] at hg
    exact hg

end BMSZ.Theory.LeviExtension.Effective
