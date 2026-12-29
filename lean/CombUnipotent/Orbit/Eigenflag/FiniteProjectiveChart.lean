import CombUnipotent.Orbit.Eigenflag.ChartDenominators
import CombUnipotent.Orbit.Eigenflag.FiniteAway

/-! # Local finiteness for a projective incidence avoiding infinity -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial
open scoped Pointwise

variable {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {m : Ideal R}
  {h : MvPolynomial σ R} {n : ℕ}

variable {A : Type*} [CommRing A] [Algebra R A] {r : R}
  {f : MvPolynomial σ R →ₐ[R] A}

/-- If the cone over the fibre at infinity is supported at the
vertex, one principal open contains the fibre, misses infinity and
makes the entire dehomogenized chart finite over the base.
The chart algebra can be any quotient with the indicated equations. -/
theorem finite_projective_chart [Finite σ] (hv : vertex_fibre I m h)
    (hi : cone_ideal I) (hh : h.IsHomogeneous 1)
    (hk : I ≤ RingHom.ker f.toRingHom) (hf : f h = 1) (hs : Function.Surjective f) :
    ∃ r : R, r - 1 ∈ m ∧
      (∀ {K : Type*} [Field K] (p : MvPolynomial σ R →+* K),
        I ≤ RingHom.ker p → p (C r) ≠ 0 → (∃ i, p (X i) ≠ 0) → p h ≠ 0) ∧
      (Localization.awayMap (algebraMap R A) r).Finite := by
  obtain ⟨r,hr,n,hd⟩ := hv.reduce hi hh
  exact ⟨r,hr,fun p ↦ hd.no_infinity p,finite_away_of_clear (chart_piece_finite f n)
    (hd.clear hk hh hf hs)⟩

end BMSZ.Orbit.Eigenflag
