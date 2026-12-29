import CombUnipotent.Orbit.Eigenflag.ChartPiece

/-! # Clearing denominators in the affine chart by induction on polynomials -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial
open scoped Pointwise

variable {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {m : Ideal R}
  {h : MvPolynomial σ R} {n : ℕ}

variable {A : Type*} [CommRing A] [Algebra R A] {r : R}
  {f : MvPolynomial σ R →ₐ[R] A}

/-- The affine chart is spanned by one finite piece after allowing
a varying denominator. No uniform bound on powers is required. -/
theorem degree_reduction.clear (hd : degree_reduction I h r n)
    (hi : I ≤ RingHom.ker f.toRingHom) (hh : h.IsHomogeneous 1) (hf : f h = 1)
    (hs : Function.Surjective f) (b : A) :
    ∃ d : ℕ, r^d • b ∈ chart_piece f n := by
  obtain ⟨p,rfl⟩ := hs b
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    rw [pow_zero,one_smul,show C a = algebraMap R _ a from rfl,f.commutes]
    simpa only [Algebra.smul_def,mul_one] using
      (chart_piece f n).smul_mem a (chart_piece_one hh hf n)
  | add p q hp hq =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    refine ⟨i+j,?_⟩
    rw [map_add,smul_add]
    apply (chart_piece f n).add_mem
    · rw [Nat.add_comm,pow_add,mul_smul]
      exact (chart_piece f n).smul_mem _ hi
    · rw [pow_add,mul_smul]
      exact (chart_piece f n).smul_mem _ hj
  | mul_X p i hp =>
    obtain ⟨d,hp⟩ := hp
    refine ⟨d+1,?_⟩
    rw [pow_succ',mul_smul,map_mul,← smul_mul_assoc]
    exact hd.stable hi hf hp i

end BMSZ.Orbit.Eigenflag
