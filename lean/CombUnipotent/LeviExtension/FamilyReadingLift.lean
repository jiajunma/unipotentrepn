import CombUnipotent.LeviExtension.FamilyReadingValue
import CombUnipotent.LeviExtension.FamilyReadingLocal
import CombUnipotent.LeviExtension.GeometricFibreLift
import CombUnipotent.LeviExtension.FamilyReadingAlgebra
import CombUnipotent.LeviExtension.FamilyReadingAgreement
import CombUnipotent.LeviExtension.FamilyReadingEquation

/-! # Lift a rational family from its simultaneous complex realizations whenever time is nonzero at the local parameter point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι B : Type} [Fintype ι] [CommRing B] [Algebra ℂ B]
    (b : ι → R) (F : ι → E → ℂ) (c : ι → B)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift a rational family from its simultaneous complex realizations whenever time is nonzero at the local parameter point. -/
theorem family_reading_lift [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ B] [IsAlgClosed Ω]
    (hx : local_point (fun j ↦ r (k j)))
    (t : σ) (ht : r (k t) ≠ 0)
    (hv : ∀ i, rational_value e (fun j ↦ r (k j)) (F i) (r (b i)))
    (hl : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ w : B →ₐ[ℂ] ℂ, ∀ i, w (c i) = F i y)) :
    ∃ w : B →ₐ[ℂ] Ω, ∀ i, w (c i) = r (b i) := by
  obtain ⟨d, hd, hval⟩ := family_reading_value e k r hx F b hv
  obtain ⟨d', hd', hloc⟩ := family_reading_local e k r hx
    (fun y ↦ ∃ w : B →ₐ[ℂ] ℂ, ∀ i, w (c i) = F i y) t ht hl
  have hgeom : ∃ w : B →ₐ[ℂ] Ω, ∀ a : MvPolynomial ι ℂ,
      w (aeval c a) = aeval (fun j ↦ r (b j)) a := by
    refine geometric_fibre_lift (A := MvPolynomial ι ℂ) (f := aeval c)
      (x := aeval (fun j ↦ r (b j))) (i := aeval b) (r := r)
      (hi := ?_) (d := d * d') (hd := ?_) (hl := ?_)
    · exact family_reading_algebra (fun j ↦ r (b j)) b r (fun j ↦ rfl)
    · rw [map_mul]
      exact mul_ne_zero hd hd'
    · intro z hz hzd
      have hdd : z d * z d' ≠ 0 := by
        simpa only [map_mul] using hzd
      have hz_d : z d ≠ 0 := by
        intro h
        apply hdd
        rw [h, zero_mul]
      have hz_d' : z d' ≠ 0 := by
        intro h
        apply hdd
        rw [h, mul_zero]
      obtain ⟨w, hw⟩ := hloc z hz_d'
      have h' : ∀ i : ι, w (c i) = z (b i) := by
        intro i
        exact (hw i).trans (hval z hz hz_d i)
      refine ⟨w, ?_⟩
      intro a
      exact family_reading_agreement c z b w h' a
  obtain ⟨w, hw⟩ := hgeom
  refine ⟨w, ?_⟩
  exact family_reading_equation (fun j ↦ r (b j)) c w hw

end BMSZ.Theory.LeviExtension.Effective
