import CombUnipotent.Orbit.Eigenflag.VertexFibre

/-! # A single principal open and the reduction of forms -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial
open scoped Pointwise

variable {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {m : Ideal R}
  {h : MvPolynomial σ R} {n : ℕ}

/-- Every form of degree one higher reduces to a multiple of the
chart coordinate modulo the cone ideal, after one common scaling. -/
def degree_reduction (I : Ideal (MvPolynomial σ R)) (h : MvPolynomial σ R)
    (r : R) (n : ℕ) : Prop :=
  ∀ p : MvPolynomial σ R, p.IsHomogeneous (n+1) →
    ∃ q : MvPolynomial σ R, q.IsHomogeneous n ∧ r • p - h * q ∈ I

theorem vertex_fibre.reduce [Finite σ] (hv : vertex_fibre I m h)
    (hi : cone_ideal I) (hh : h.IsHomogeneous 1) :
    ∃ r : R, r - 1 ∈ m ∧ ∃ n, degree_reduction I h r n := by
  obtain ⟨n,hn⟩ := hv.components hi hh
  obtain ⟨r,hr,hs⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (homogeneousSubmodule_fg σ R (n+1)) le_rfl hn
  refine ⟨r,hr,n,fun p hp ↦ ?_⟩
  obtain ⟨a,ha,b,⟨q,hq,rfl⟩,he⟩ := Submodule.mem_sup.mp
    (hs (Submodule.smul_mem_pointwise_smul p r _ hp))
  refine ⟨q,hq,?_⟩
  change a + h * q = r • p at he
  rw [← he,add_sub_cancel_right]
  exact ha

/-- The chosen hyperplane avoids the entire projective fibre over
every field point in the resulting principal open. -/
theorem degree_reduction.no_infinity {r : R} (hd : degree_reduction I h r n)
    {K : Type*} [Field K] (f : MvPolynomial σ R →+* K)
    (hi : I ≤ RingHom.ker f) (hr : f (C r) ≠ 0) (he : ∃ i, f (X i) ≠ 0) :
    f h ≠ 0 := by
  obtain ⟨i,hi'⟩ := he
  have hm : (X (R := R) i ^ (n+1)).IsHomogeneous (n+1) := by
    simpa only [one_mul] using (isHomogeneous_X (R := R) i).pow (n+1)
  obtain ⟨q,_,hq⟩ := hd _ hm
  intro hh
  have ha := RingHom.mem_ker.mp (hi hq)
  rw [smul_eq_C_mul,map_sub,map_mul,map_mul,hh,zero_mul,sub_zero,map_pow] at ha
  exact mul_ne_zero hr (pow_ne_zero _ hi') ha

end BMSZ.Orbit.Eigenflag
