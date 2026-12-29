import CombUnipotent.Orbit.Eigenflag.AffineSlice
import CombUnipotent.Orbit.Eigenflag.ProjectiveImage

/-! # Local finiteness and projection of the reduced affine slice -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}
  {h : MvPolynomial σ R}

/-- A homogeneous chart avoiding the hyperplane at infinity
does not lose any point of the projected cone. -/
theorem projection_slice_iff (hs : ∀ x z, (x,z) ∈ S → ∀ c : k, (x,c • z) ∈ S)
    (hh : h.IsHomogeneous 1) (he : ∀ z, (x,z) ∈ S → z ≠ 0 → cone_eval x z h ≠ 0) :
    x ∈ projective_image S ↔ ∃ z, (x,z) ∈ affine_slice S h := by
  constructor
  · rintro ⟨z,hz,hn⟩
    refine ⟨(cone_eval x z h)⁻¹ • z,hs x z hz _,?_⟩
    change cone_eval x ((cone_eval x z h)⁻¹ • z) h = 1
    rw [cone_eval_smul hh,pow_one,inv_mul_cancel₀ (he z hz hn)]
  · rintro ⟨z,hz⟩
    exact ⟨z,hz.1,slice_nonzero hh hz⟩

/-- Finiteness after restricting both rings to a principal open. -/
abbrev finite_over {A : Type*} [CommRing A] (f : R →+* A) (r : R) :=
  (Localization.awayMap f r).Finite

theorem finite_affine_slice [IsAlgClosed k] [Algebra.FiniteType k R] [Finite σ]
    (hc : cone_closed S)
    (hs : ∀ x z, (x,z) ∈ S → ∀ c : k, (x,c • z) ∈ S)
    (hh : h.IsHomogeneous 1)
    (he : ∀ z, (x,z) ∈ S → z ≠ 0 → cone_eval x z h ≠ 0) :
    ∃ r : R, x r = 1 ∧
      (∀ y z, (y,z) ∈ S → y r ≠ 0 → z ≠ 0 → cone_eval y z h ≠ 0) ∧
      finite_over (algebraMap R (slice_ring S h)) r := by
  apply finite_cone_chart hc hs hh he (Ideal.Quotient.mkₐ R (cone_equations (affine_slice S h)))
  · intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (slice_le hp)
  · exact Ideal.Quotient.eq.mpr slice_unit
  · exact Ideal.Quotient.mkₐ_surjective R _

end BMSZ.Orbit.Eigenflag
