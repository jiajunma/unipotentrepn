import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalMax
import CombUnipotent.LeviExtension.SlicePrincipalPrime

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- A prime of the point family with a separating function. -/
theorem slice_principal_choice
    [IsNoetherianRing A] [Nonempty X]
    (χ : X → A →+* ℂ) :
    ∃ (J : Ideal A) (s : A), J.IsPrime ∧ (∃ x : X, χ x s ≠ 0) ∧ J = principalEquations χ s := by
  obtain ⟨s, h, hm⟩ := slice_principal_max χ
  exact ⟨principalEquations χ s, s, slice_principal_prime χ s h hm, h, rfl⟩

end BMSZ.Theory.LeviExtension.Effective
