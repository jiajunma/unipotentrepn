import CombUnipotent.LeviExtension.RationalGraphOpen
import CombUnipotent.LeviExtension.FamilyReadingOpen
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # One product scalar simultaneously controls all coordinate readings -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι : Type} [Fintype ι] (d : ι → R)

/-- One product scalar simultaneously controls all coordinate readings. -/
theorem family_reading_value (hx : local_point (fun j ↦ r (k j)))
    (F : ι → E → ℂ) (b : ι → R)
    (hF : ∀ i : ι, rational_value e (fun j ↦ r (k j)) (F i) (r (b i))) :
    ∃ a : R, r a ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, (∀ t : R, r t = 0 → z t = 0) → z a ≠ 0 →
      ∀ i : ι, F i (e.symm (fun j ↦ z (k j))) = z (b i) := by
  classical
  have h : ∀ i : ι, ∃ c : R, r c ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, (∀ t : R, r t = 0 → z t = 0) → z c ≠ 0 → F i (e.symm (fun j ↦ z (k j))) = z (b i) := fun i ↦
    rational_graph_open e k r hx (F i) (b i) (hF i)
  refine ⟨∏ i : ι, Classical.choose (h i), ?_, ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro i hi
    exact (Classical.choose_spec (h i)).1
  · intro z hz hza i
    apply (Classical.choose_spec (h i)).2 z hz
    have hprod : (∏ j : ι, z (Classical.choose (h j))) ≠ 0 := by
      rw [← map_prod]
      exact hza
    rw [Finset.prod_ne_zero_iff] at hprod
    exact hprod i (Finset.mem_univ i)

end BMSZ.Theory.LeviExtension.Effective
