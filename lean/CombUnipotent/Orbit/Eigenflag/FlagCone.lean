import CombUnipotent.Orbit.Eigenflag.RegularShift
import CombUnipotent.Orbit.Eigenflag.FlagTensorSpecialization

/-! # The cone in ordinary polynomial coordinates and the eigenflag projection -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

/-- The matrix displacement and the scalar in ordinary affine
coordinates on the base. -/
def base_pair (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) :
    C.g × ℂ := b.symm (fun i ↦ x (X i))

/-- The actual incidence cone over the affine base at T. -/
def flag_cone (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) :
    Set ((MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ)) :=
  {q | flag_tensor C xs k (T + (base_pair b q.1).1.val) (base_pair b q.1).2 (d.symm q.2)}

omit [FiniteDimensional ℂ V] in
theorem flag_cone_scale (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z : σ → ℂ)
    (h : (x,z) ∈ flag_cone T xs b d) (c : ℂ) : (x,c • z) ∈ flag_cone T xs b d := by
  change flag_tensor C xs k _ _ (d.symm z) at h
  change flag_tensor C xs k _ _ (d.symm (c • z))
  rw [map_smul]
  exact h.scale c

theorem flag_projection_iff (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) :
    x ∈ projective_image (flag_cone T xs b d) ↔
      ∃ P, incidence C xs k (T + (base_pair b x).1.val) (base_pair b x).2 P := by
  rw [← flag_tensor_exists]
  constructor
  · rintro ⟨z,hz,hn⟩
    exact ⟨d.symm z,hz,(map_ne_zero_iff d.symm d.symm.injective).mpr hn⟩
  · rintro ⟨p,hp,hn⟩
    refine ⟨d p,?_,(map_ne_zero_iff d d.injective).mpr hn⟩
    change flag_tensor C xs k _ _ (d.symm (d p))
    rw [d.symm_apply_apply]
    exact hp

end BMSZ.Orbit.Eigenflag
