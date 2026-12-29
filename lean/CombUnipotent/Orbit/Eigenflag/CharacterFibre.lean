import CombUnipotent.Orbit.Eigenflag.NormalizedFibre
import CombUnipotent.Orbit.Eigenflag.IndexCharacters

/-! # The fibre of characters at the centred top matrix -/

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

theorem central_planes_nonempty_finite (hp : Partition o xs) (hk : 0 < k)
    (h₂ : second xs ≤ k) (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) :
    Nonempty (central_planes C T xs k) ∧ Finite (central_planes C T xs k) := by
  have hn : {P | admissible C T xs k P}.ncard ≠ 0 := by
    rw [top_flag_count hp hk h₂ he ht hc]
    split <;> decide
  exact ⟨(Set.nonempty_of_ncard_ne_zero hn).to_subtype,Set.finite_of_ncard_ne_zero hn⟩

/-- Character fibre of the actual inclusion on the principal open,
indexed by all admissible planes. Both evaluations are specified on
every original polynomial. -/
theorem character_fibre [Finite τ] [Finite σ]
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (h : separates_over T xs b L r) (hr : aeval (b 0) r = 1)
    (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) :
    ∃ (p : projected_open T xs k b r →ₐ[ℂ] ℂ)
      (F : central_planes C T xs k → σ → ℂ)
      (χ : central_planes C T xs k → slice_open T xs b d L r →ₐ[ℂ] ℂ),
      (∀ f, p (projected_class T xs k b r f) = aeval (b 0) f) ∧
      (∀ P, plane_line P.val (d.symm (F P)) ∧ d.symm (F P) L = 1) ∧
      (∀ P f, χ P (slice_class T xs b d L r f) = cone_eval (aeval (b 0)) (F P) f) ∧
      Function.Injective χ ∧
      ∀ y : slice_open T xs b d L r →ₐ[ℂ] ℂ, y.comp (open_pullback T xs b d L r) = p ↔
        ∃ P, χ P = y := by
  obtain ⟨P⟩ := (central_planes_nonempty_finite hp hk h₂ he ht hc).1
  obtain ⟨p,hp'⟩ := centre_character ht hr P.prop
  obtain ⟨F,hF,hi,hf⟩ := normalized_fibre ht (h.centre hr) b d
  obtain ⟨χ,hχ,hj,hx⟩ := index_characters ht hp' (hr ▸ one_ne_zero) hi hf
  exact ⟨p,F,χ,hp',hF,hχ,hj,hx⟩

end BMSZ.Orbit.Eigenflag
