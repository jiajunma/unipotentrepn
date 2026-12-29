import CombUnipotent.Orbit.Eigenflag.SliceNumerator

/-! # Simultaneous polynomial recovery of the normalized coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

variable {s : ℂ} {W : Fin k → V} {p : Brackets V k}

/-- The class of a relative coordinate on the reduced slice. -/
def slice_coordinate [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (i : σ) : flag_ring T xs b d L :=
  Ideal.Quotient.mk _ (X i)

omit [FiniteDimensional ℂ V] in
theorem coordinate_relation [Finite σ] {i : σ} {r q : MvPolynomial τ ℂ}
    (he : ∀ y u, (y,u) ∈ flag_slice T xs b d L → y r * u i = y q) :
    algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) r *
        slice_coordinate T xs b d L i =
      algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) q := by
  let f := Ideal.Quotient.mk (cone_equations (flag_slice T xs b d L))
  change f (MvPolynomial.C r) * f (X i) = f (MvPolynomial.C q)
  rw [← map_mul,Ideal.Quotient.eq]
  apply mem_cone_equations.mpr
  intro y u hu
  rw [map_sub,map_mul,cone_eval_C,cone_eval_X,cone_eval_C,he y u hu,sub_self]

/-- On the reduced normalized incidence, a single base polynomial
nonzero at the chosen point clears all relative coordinates.
The identities hold everywhere, including at scalar zero. -/
theorem recover_slice_coordinates [Finite σ] [Finite τ]
    (hz : (x,z) ∈ flag_slice T xs b d L) (hs : (base_pair b x).2 ≠ 0) :
    ∃ r : MvPolynomial τ ℂ, x r = 1 ∧ ∀ i : σ, ∃ q : MvPolynomial τ ℂ,
      algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) r *
          slice_coordinate T xs b d L i =
        algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) q := by
  obtain ⟨W,hw⟩ := slice_pivot hz hs
  obtain ⟨r,hr⟩ := numerator_polynomial b T xs.length W (bracket_functional L)
  refine ⟨r,(hr x).trans hw,fun i ↦ ?_⟩
  obtain ⟨q,hq⟩ := numerator_polynomial b T xs.length W
    (LinearMap.proj i ∘ₗ d.toLinearMap)
  refine ⟨q,coordinate_relation fun y u hu ↦ ?_⟩
  rw [hr,hq]
  let t := plane_numerator (T + (base_pair b y).1.val) (base_pair b y).2 xs.length W
  change t L * u i = d t i
  have ht : t = t L • d.symm u := slice_numerator hu W
  exact (congrArg (fun a ↦ d a i) ht |>.trans
    (by simp only [map_smul,d.apply_symm_apply,Pi.smul_apply,smul_eq_mul])).symm

end BMSZ.Orbit.Eigenflag
