import CombUnipotent.Orbit.Eigenflag.PlaneSeparator
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # A polynomial test for a common chart on the dual space -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {σ : Type*} {L : Fin k → Dual ℂ V}

omit [FiniteDimensional ℂ V] in
/-- A fixed bracket is a polynomial in the test covectors. -/
theorem plane_line.polynomial {p : Brackets V k} (hp : plane_line P p)
    [Finite σ] (e : (Fin k → Dual ℂ V) ≃ₗ[ℂ] (σ → ℂ)) :
    ∃ q : MvPolynomial σ ℂ, ∀ M, aeval (e M) q = p M := by
  obtain ⟨_,v,c,_,rfl⟩ := hp
  let l (i j : Fin k) : Dual ℂ (Fin k → Dual ℂ V) :=
    (Dual.eval ℂ V (v j)) ∘ₗ LinearMap.proj i
  have h (i j : Fin k) := dual_value.linear (a := 0) e (fun _ ↦ rfl) (l i j)
  let F (M : Fin k → Dual ℂ V) := Matrix.of fun i j ↦ M i (v j)
  obtain ⟨q,hq,_⟩ := dual_value.det (F := F)
    (N := Matrix.of fun i j ↦ (0,l i j (affine_direction e 0))) h
  refine ⟨MvPolynomial.C c * q,fun M ↦ ?_⟩
  rw [map_mul,aeval_C,hq,_root_.smul_apply,smul_eq_mul,plucker_det]
  rfl

/-- The open set of tests separating a plane is principal and nonempty. -/
theorem plane_polynomial (hd : finrank ℂ P = k)
    [Finite σ] (e : (Fin k → Dual ℂ V) ≃ₗ[ℂ] (σ → ℂ)) :
    ∃ q : MvPolynomial σ ℂ, q ≠ 0 ∧ ∀ M, aeval (e M) q ≠ 0 ↔ separates_plane P M := by
  obtain ⟨p,hp,hn⟩ := plane_line_exists hd
  obtain ⟨q,hq⟩ := hp.polynomial e
  obtain ⟨M,hm⟩ := bracket_nonzero hn
  refine ⟨q,fun hz ↦ hm ?_,fun N ↦ ?_⟩
  · rw [← hq,hz,map_zero]
  · rw [hq,hp.nonzero_iff hn]

end BMSZ.Orbit.Eigenflag
