import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.ScalarTranslateFamily
import CombUnipotent.LeviExtension.ValueExpansion

/-! # Expanding a constant using translates indexed by a subgroup -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- Restrict the translating parameter before choosing the basis.
The points in this expansion therefore lie in the required subgroup. -/
theorem levi_translate_expansion (hs : ClassicalCover s) (H : Subgroup G)
    (z : G) {x : G → ℂ} (hx : x ∈ CoverRing.ring s) :
    ∃ (n : ℕ) (t : Fin n → H) (b : Fin n → H → ℂ),
      (∀ i, b i ∈ leviRing s H) ∧
      ∀ h : H, x z = ∑ i, b i h * x (z * (t i).val⁻¹ * h.val) := by
  obtain ⟨n, t, b, hb, _, he⟩ := value_expansion
    (regular_vector_restriction H (scalar_translate_family hs z hx))
  refine ⟨n, t, b, hb, fun h ↦ ?_⟩
  have e := congrFun (he h) h.val
  simp only [mul_assoc, inv_mul_cancel, mul_one, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at e ⊢
  exact e

end BMSZ.Theory.LeviExtension.CompactBase
