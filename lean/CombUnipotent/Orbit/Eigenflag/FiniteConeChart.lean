import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # A finite affine chart over a principal neighbourhood of the fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}

variable {h : MvPolynomial σ R}

/-- On geometric points, the principal open of the degree reduction
contains the original fibre and avoids the hyperplane at infinity. -/
theorem cone_open {r : R}
    (hr : r - 1 ∈ RingHom.ker x.toRingHom)
    (hd : ∀ p : MvPolynomial σ R →+* k, cone_equations S ≤ RingHom.ker p →
      p (C r) ≠ 0 → (∃ i, p (X i) ≠ 0) → p h ≠ 0) :
    x r = 1 ∧ ∀ y z, (y,z) ∈ S → y r ≠ 0 → z ≠ 0 → cone_eval y z h ≠ 0 := by
  constructor
  · change x (r-1) = 0 at hr
    rwa [map_sub,map_one,sub_eq_zero] at hr
  · intro y z hz hr' hn
    have hne : ∃ i, z i ≠ 0 := Function.ne_iff.mp hn
    obtain ⟨i,hi⟩ := hne
    exact hd (cone_eval y z).toRingHom (point_on_cone hz)
      (by change cone_eval y z _ ≠ 0; rwa [cone_eval_C])
      ⟨i,by change cone_eval y z _ ≠ 0; rwa [cone_eval_X]⟩

/-- Finiteness for a chart presented by the ordinary polynomials
on a closed cone and the normalization of the removable scale. -/
theorem finite_cone_chart [IsAlgClosed k] [Algebra.FiniteType k R] [Finite σ]
    (hc : cone_closed S)
    (hs : ∀ y z, (y,z) ∈ S → ∀ c : k, (y,c • z) ∈ S)
    (hh : h.IsHomogeneous 1)
    (he : ∀ z, (x,z) ∈ S → z ≠ 0 → cone_eval x z h ≠ 0)
    {A : Type*} [CommRing A] [Algebra R A] (f : MvPolynomial σ R →ₐ[R] A)
    (hi : cone_equations S ≤ RingHom.ker f.toRingHom)
    (hf : f h = 1) (hu : Function.Surjective f) :
    ∃ r : R, x r = 1 ∧
      (∀ y z, (y,z) ∈ S → y r ≠ 0 → z ≠ 0 → cone_eval y z h ≠ 0) ∧
      (Localization.awayMap (algebraMap R A) r).Finite := by
  obtain ⟨r,hr,hd,ht⟩ :=
    finite_projective_chart (hc.vertex he) (cone_homogeneous hs) hh hi hf hu
  obtain ⟨hx,ho⟩ := cone_open (S := S) (h := h) hr hd
  exact ⟨r,hx,ho,ht⟩

end BMSZ.Orbit.Eigenflag
