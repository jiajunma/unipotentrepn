import CombUnipotent.LeviExtension.FamilyReadingLift
import CombUnipotent.LeviExtension.FamilyReadingPoint
import CombUnipotent.LeviExtension.FamilyReadingFamily

/-! # Transfer a tuple of rational readings to an algebraically closed extension from a punctured family of complex lifts -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [Finite σ] [Fintype ι] [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Transfer a tuple of rational readings to an algebraically closed extension from a punctured family of complex lifts. -/
theorem rational_graph_lift [Algebra.FiniteType ℂ B] [IsAlgClosed Ω]
    (hx : local_point x) (t : σ) (ht : x t ≠ 0)
    (hv : ∀ i, rational_value e x (F i) (b i))
    (hl : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ w : B →ₐ[ℂ] ℂ, ∀ i, w (c i) = F i y)) :
    ∃ w : B →ₐ[ℂ] Ω, ∀ i, w (c i) = b i := by
  classical
  let R₀ := MvPolynomial (σ ⊕ ι) ℂ
  let r : R₀ →ₐ[ℂ] Ω := aeval (Sum.elim x b)
  let k : σ → R₀ := fun j ↦ (X (Sum.inl j : σ ⊕ ι) : R₀)
  let u : ι → R₀ := fun i ↦ (X (Sum.inr i : σ ⊕ ι) : R₀)
  have hx' : local_point (fun j ↦ r (k j)) := by
    simpa [r, k, R₀] using
      (family_reading_point (x := x) (b := b) hx)
  have hkt : r (k t) = x t := by
    simpa [r, k, R₀] using
      (family_reading_coordinates (x := x) (b := b) t)
  have ht' : r (k t) ≠ 0 := by
    rw [hkt]
    exact ht
  have hv' : ∀ i, rational_value e (fun j ↦ r (k j)) (F i) (r (u i)) := by
    simpa [r, k, u, R₀] using
      (family_reading_family (e := e) (x := x) (b := b) (F := F) hv)
  obtain ⟨w, hw⟩ := family_reading_lift
    (R := R₀) (σ := σ) (ι := ι) (e := e) (r := r) (k := k) (b := u)
    (F := F) (c := c) (t := t) (hx := hx') (ht := ht') (hv := hv') (hl := hl)
  refine ⟨w, fun i ↦ ?_⟩
  rw [hw i]
  simpa [r, u, R₀] using
    (family_reading_projection (x := x) (b := b) i)

end BMSZ.Theory.LeviExtension.Effective
