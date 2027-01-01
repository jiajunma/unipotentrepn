import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalRestrict
import CombUnipotent.LeviExtension.SlicePrincipalWitness

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- Further nonempty restriction does not enlarge a maximal ideal in this family. -/
theorem slice_principal_same
    (χ : X → A →+* ℂ)
    (s : A)
    (hm : ∀ r : A, (∃ x : X, χ x r ≠ 0) → ¬principalEquations χ s < principalEquations χ r)
    (f : A)
    (hf : f ∉ principalEquations χ s) :
    principalEquations χ s = principalEquations χ (s * f) := by
  have hle := slice_principal_restrict χ s f
  by_contra hne
  exact (hm (s * f) (slice_principal_witness χ s f hf))
    (lt_of_le_of_ne hle hne)

end BMSZ.Theory.LeviExtension.Effective
