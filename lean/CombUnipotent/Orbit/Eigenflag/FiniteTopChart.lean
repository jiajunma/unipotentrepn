import CombUnipotent.Orbit.Eigenflag.FlagSlice

/-! # A common finite chart at every induced top matrix -/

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

/-- The actual normalized incidence is finite over one principal
neighbourhood of the origin and has exactly the required image there. -/
theorem finite_flag_chart [Finite σ] [Finite τ]
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (ht : T ∈ C.g) (h : covers_flags C T xs 0 L) :
    ∃ r : MvPolynomial τ ℂ, aeval (b 0) r = 1 ∧
      finite_over (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L)) r ∧
      ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x r ≠ 0 →
        covers_flags C (T + (base_pair b x).1.val) xs (base_pair b x).2 L ∧
        ((∃ z, (x,z) ∈ flag_slice T xs b d L) ↔ base_pair b x ∈ incidence_image C T xs k) := by
  let x₀ : MvPolynomial τ ℂ →ₐ[ℂ] ℂ := aeval (b 0)
  have h₀ : covers_flags C (T + (base_pair b x₀).1.val) xs (base_pair b x₀).2 L := by
    unfold x₀
    rw [base_pair_eval,Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero]
    exact h
  obtain ⟨r,hr,ho,hf⟩ := finite_affine_slice
    (flag_cone_closed (d := d) ht) flag_cone_scale bracket_form_degree
    (covers_flags_iff.mp h₀)
  refine ⟨r,hr,hf,fun x hx ↦ ?_⟩
  have he := (covers_flags_iff (x := x) (T := T) (xs := xs) (b := b) (d := d)
    (L := L)).mpr fun z hz ↦ ho x z hz hx
  exact ⟨he,flag_slice_project he⟩

/-- Local finiteness at a top matrix, with the same normalization
for all flags. The image uses the full complex isometry group. -/
theorem finite_top_chart [Finite σ] [Finite τ]
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (hp : Partition o xs) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    ∃ (L : Fin k → Dual ℂ V) (r : MvPolynomial τ ℂ), aeval (b 0) r = 1 ∧
      finite_over (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L)) r ∧
      ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x r ≠ 0 →
        covers_flags C (T + (base_pair b x).1.val) xs (base_pair b x).2 L ∧
        ((∃ z, (x,z) ∈ flag_slice T xs b d L) ↔ base_pair b x ∈ incidence_image C T xs k) := by
  obtain ⟨L,hL⟩ := covers_top hp h₂ he ht hc
  exact ⟨L,finite_flag_chart b d ht hL⟩

end BMSZ.Orbit.Eigenflag
