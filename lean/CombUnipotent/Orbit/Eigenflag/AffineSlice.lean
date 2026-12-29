import CombUnipotent.Orbit.Eigenflag.ConeEquations

/-! # The reduced affine chart of a geometric cone -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}
  {h : MvPolynomial σ R}

/-- The chart is defined by all polynomials on the normalized
representatives. This gives it its reduced structure. -/
def affine_slice (S : Set ((R →ₐ[k] k) × (σ → k))) (h : MvPolynomial σ R) :
    Set ((R →ₐ[k] k) × (σ → k)) :=
  {a | a ∈ S ∧ cone_eval a.1 a.2 h = 1}

abbrev slice_ring (S : Set ((R →ₐ[k] k) × (σ → k))) (h : MvPolynomial σ R) :=
  MvPolynomial σ R ⧸ cone_equations (affine_slice S h)

theorem slice_le :
    cone_equations S ≤ cone_equations (affine_slice S h) :=
  fun _ hp ↦ mem_cone_equations.mpr fun x z hz ↦ mem_cone_equations.mp hp x z hz.1

theorem slice_unit :
    h - 1 ∈ cone_equations (affine_slice S h) := by
  refine mem_cone_equations.mpr fun x z hz ↦ ?_
  rw [map_sub,map_one,hz.2,sub_self]

theorem slice_closed (hs : cone_closed S) : cone_closed (affine_slice S h) := by
  intro x z hz
  refine ⟨hs _ _ (slice_le.trans hz),?_⟩
  have he : cone_eval x z (h - 1) = 0 := hz slice_unit
  rwa [map_sub,map_one,sub_eq_zero] at he

theorem slice_nonzero (hh : h.IsHomogeneous 1)
    (hz : (x,z) ∈ affine_slice S h) : z ≠ 0 := by
  intro he
  have ht := cone_eval_smul hh x 0 z
  rw [zero_smul,← he,hz.2,pow_one,zero_mul] at ht
  exact one_ne_zero ht

end BMSZ.Orbit.Eigenflag
