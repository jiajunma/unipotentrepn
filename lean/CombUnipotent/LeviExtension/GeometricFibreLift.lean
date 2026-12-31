import CombUnipotent.LeviExtension.ClosedPointOpen
import CombUnipotent.LeviExtension.GeometricFibrePrime
import CombUnipotent.LeviExtension.GeometricFibreQuotient
import CombUnipotent.LeviExtension.GeometricFibreInjective
import CombUnipotent.LeviExtension.GeometricFibreFinite
import CombUnipotent.LeviExtension.GeometricFibreExtend
import CombUnipotent.LeviExtension.GeometricFibreRestrict

/-! # Lift a geometric character through a complex algebra map from specializations on a principal open in a finite type parameter algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift a geometric character through a complex algebra map from specializations on a principal open in a finite type parameter algebra. -/
theorem geometric_fibre_lift [Algebra.FiniteType ℂ B] [IsAlgClosed Ω]
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (i : A →ₐ[ℂ] R) (r : R →ₐ[ℂ] Ω) (hi : ∀ a, r (i a) = x a)
    (d : R) (hd : r d ≠ 0)
    (hl : ∀ z : R →ₐ[ℂ] ℂ, (∀ a : R, r a = 0 → z a = 0) → z d ≠ 0 →
      ∃ w : B →ₐ[ℂ] ℂ, ∀ a, w (f a) = z (i a)) :
    ∃ w : B →ₐ[ℂ] Ω, ∀ a, w (f a) = x a := by
  have hsep : ∀ a : A, x a ≠ 0 → ∃ w : B →ₐ[ℂ] ℂ,
      (∀ t : A, x t = 0 → w (f t) = 0) ∧ w (f a) ≠ 0 := by
    intro a ha
    have hia : r (i a) ≠ 0 := by
      rw [hi]
      exact ha
    obtain ⟨z, hz0, hzd, hzia⟩ := closed_point_open r (i a) d hd hia
    obtain ⟨w, hw⟩ := hl z hz0 hzd
    refine ⟨w, ?_, ?_⟩
    · intro t ht
      rw [hw t]
      apply hz0
      rw [hi]
      exact ht
    · rw [hw a]
      exact hzia
  obtain ⟨Q, hQp, hQc⟩ := geometric_fibre_prime f x hsep
  letI : Q.IsPrime := hQp
  let P : Ideal A := RingHom.ker x.toRingHom
  have hQ : Q.comap f.toRingHom = P := hQc
  obtain ⟨g, hg_inj, hg_eq⟩ := geometric_fibre_quotient P Q f hQ
  obtain ⟨y, hy_inj, hy_eq⟩ := geometric_fibre_injective P x rfl
  letI : Algebra.FiniteType ℂ (B ⧸ Q) := geometric_fibre_finite Q
  obtain ⟨w, hw⟩ := geometric_fibre_extend g y hg_inj hy_inj
  have hg' : ∀ a : A, g ((Ideal.Quotient.mkₐ ℂ P) a) =
      (Ideal.Quotient.mkₐ ℂ Q) (f a) := by
    intro a
    simpa using hg_eq a
  have hy' : ∀ a : A, y ((Ideal.Quotient.mkₐ ℂ P) a) = x a := by
    intro a
    simpa using hy_eq a
  exact geometric_fibre_restrict P Q f x g y hg' hy' w hw

end BMSZ.Theory.LeviExtension.Effective
