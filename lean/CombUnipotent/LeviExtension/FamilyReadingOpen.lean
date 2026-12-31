import CombUnipotent.LeviExtension.FamilyReadingProduct
import CombUnipotent.LeviExtension.FamilyReadingEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # The product of the individual witnesses works simultaneously -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι : Type} [Fintype ι] (d : ι → R)

/-- The product of the individual witnesses works simultaneously. -/
theorem family_reading_open (P : ι → (R →ₐ[ℂ] ℂ) → Prop)
    (h : ∀ i, ∃ a : R, r a ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, (∀ b : R, r b = 0 → z b = 0) → z a ≠ 0 → P i z) :
    ∃ a : R, r a ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, (∀ b : R, r b = 0 → z b = 0) → z a ≠ 0 → ∀ i, P i z := by
  classical
  choose A hA using h
  refine ⟨∏ i, A i, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hA i).1
  · intro z hz hza i
    apply (hA i).2 z hz
    have hprod : ∏ j, z (A j) ≠ 0 := by
      simpa only [map_prod] using hza
    exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)

end BMSZ.Theory.LeviExtension.Effective
