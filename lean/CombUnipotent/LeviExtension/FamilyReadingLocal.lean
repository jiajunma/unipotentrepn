import CombUnipotent.LeviExtension.RationalGraphLocal
import CombUnipotent.LeviExtension.FamilyReadingTime
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Multiply the polynomial nonvanishing open by the coordinate k t -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι : Type} [Fintype ι] (d : ι → R)

/-- Multiply the polynomial nonvanishing open by the coordinate k t. -/
theorem family_reading_local
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (k : σ → R) (r : R →ₐ[ℂ] Ω)
    (hx : local_point (fun j ↦ r (k j))) (P : E → Prop) (t : σ)
    (ht : r (k t) ≠ 0) (hv : near_zero e (fun y ↦ e y t ≠ 0 → P y)) :
    ∃ a : R, r a ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, z a ≠ 0 → P (e.symm (fun j ↦ z (k j))) := by
  have hv' : ∃ q : MvPolynomial σ ℂ, aeval (0 : σ → ℂ) q ≠ 0 ∧
      ∀ y, aeval (e y) q ≠ 0 → (e y t ≠ 0 → P y) := hv
  rcases hv' with ⟨q, hq, hclose⟩
  have hnear : near_zero e (fun y ↦ aeval (e y) q ≠ 0) :=
    ⟨q, hq, fun y hy ↦ hy⟩
  obtain ⟨b, hb, hopen⟩ :=
    rational_graph_local (e := e) (k := k) (r := r) hx
      (fun y ↦ aeval (e y) q ≠ 0) hnear
  refine ⟨b * k t, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hb ht
  · intro z hza
    have hmul : z b * z (k t) ≠ 0 := by
      rw [← map_mul]
      exact hza
    have hbz : z b ≠ 0 := by
      intro hb0
      apply hmul
      rw [hb0, zero_mul]
    have hkt : z (k t) ≠ 0 := by
      intro hkt0
      apply hmul
      rw [hkt0, mul_zero]
    have hqy := hopen z hbz
    exact hclose (e.symm (fun j ↦ z (k j))) hqy
      (family_reading_time (e := e) (k := k) t z hkt)

end BMSZ.Theory.LeviExtension.Effective
