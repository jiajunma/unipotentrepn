import CombUnipotent.Orbit.Eigenflag.CharacterPoint

/-! # Indexing the characters by a geometric fibre -/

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

variable {r s q : MvPolynomial τ ℂ}

variable [Finite σ] {p : projected_open T xs k b r →ₐ[ℂ] ℂ}
  {u : slice_open T xs b d L r →ₐ[ℂ] ℂ}

omit [FiniteDimensional ℂ V] in
theorem tensor_character_unique {w : σ → ℂ}
    (hz : ∀ f, u (slice_class T xs b d L r f) = cone_eval x z f)
    (hw : ∀ f, u (slice_class T xs b d L r f) = cone_eval x w f) : z = w := by
  funext i
  exact (cone_eval_X x z i).symm.trans
    ((hz (X i)).symm.trans ((hw (X i)).trans (cone_eval_X x w i)))

/-- A geometric indexing of the normalized points gives exactly
the characters above the specified base character. -/
theorem index_characters [Finite τ] (ht : T ∈ C.g)
    (hp : ∀ f, p (projected_class T xs k b r f) = x f)
    (hr : x r ≠ 0) {ι : Type*} {F : ι → σ → ℂ} (hi : Function.Injective F)
    (he : ∀ z, (x,z) ∈ flag_slice T xs b d L ↔ ∃ i, F i = z) :
    ∃ χ : ι → slice_open T xs b d L r →ₐ[ℂ] ℂ,
      (∀ i f, χ i (slice_class T xs b d L r f) = cone_eval x (F i) f) ∧
      Function.Injective χ ∧
      ∀ y : slice_open T xs b d L r →ₐ[ℂ] ℂ, y.comp (open_pullback T xs b d L r) = p ↔ ∃ i, χ i = y := by
  choose χ hχ using fun i ↦ slice_character_exists ((he (F i)).mpr ⟨i,rfl⟩) hr
  refine ⟨χ,hχ,?_,fun y ↦ ?_⟩
  · intro i j hij
    exact hi (tensor_character_unique (hχ i) (by rw [hij]; exact hχ j))
  · constructor
    · intro hy
      obtain ⟨z,hz,hw⟩ := slice_character_point ht hp hy
      obtain ⟨i,rfl⟩ := (he z).mp hz
      exact ⟨i,slice_character_ext fun f ↦ (hχ i f).trans (hw f).symm⟩
    · rintro ⟨i,rfl⟩
      exact slice_character_projects hp (hχ i)

end BMSZ.Orbit.Eigenflag
