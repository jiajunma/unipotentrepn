import CombUnipotent.Orbit.Eigenflag.DegreeReduction

/-! # The finite module of dehomogenized forms -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial
open scoped Pointwise

variable {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {m : Ideal R}
  {h : MvPolynomial σ R} {n : ℕ}

variable {A : Type*} [CommRing A] [Algebra R A] {r : R}
  {f : MvPolynomial σ R →ₐ[R] A}

/-- Degree `n` forms on the affine chart. -/
def chart_piece (f : MvPolynomial σ R →ₐ[R] A) (n : ℕ) : Submodule R A :=
  (homogeneousSubmodule σ R n).map f.toLinearMap

theorem chart_piece_finite [Finite σ] (f : MvPolynomial σ R →ₐ[R] A) (n : ℕ) :
    (chart_piece f n).FG := (homogeneousSubmodule_fg σ R n).map _

theorem chart_piece_one (hh : h.IsHomogeneous 1) (hf : f h = 1) (n : ℕ) :
    1 ∈ chart_piece f n := by
  refine ⟨h ^ n,?_,?_⟩
  · change (h^n).IsHomogeneous n
    simpa only [one_mul] using hh.pow n
  · change f (h ^ n) = 1
    rw [map_pow,hf,one_pow]

theorem degree_reduction.stable (hd : degree_reduction I h r n)
    (hi : I ≤ RingHom.ker f.toRingHom) (hf : f h = 1)
    {a : A} (ha : a ∈ chart_piece f n) (i : σ) : r • (a * f (X i)) ∈ chart_piece f n := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,he⟩ := hd _ ((mem_homogeneousSubmodule n p |>.mp hp).mul (isHomogeneous_X (R := R) i))
  refine ⟨q,hq,?_⟩
  have ht : f (r • (p * X i) - h * q) = 0 := hi he
  rw [map_sub,map_smul,map_mul,map_mul,hf,one_mul,sub_eq_zero] at ht
  exact ht.symm

end BMSZ.Orbit.Eigenflag
