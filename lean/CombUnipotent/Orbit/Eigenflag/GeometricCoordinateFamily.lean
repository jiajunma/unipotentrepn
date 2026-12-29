import CombUnipotent.Orbit.Eigenflag.CompletedGeometricBranch

/-! # Common coordinates on the entire geometric fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}


open AdicCompletion

variable {t : MvPolynomial τ ℂ}

variable {δ : Type}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

variable [Finite τ] [Finite σ] [Finite δ]

/-- All characters in the central fibre, simultaneously equipped
with the completed coordinates from one ambient projection. -/
theorem geometric_coordinate_family
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (h : separates_over T xs b L t) (hr : aeval (b 0) t = 1)
    (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (hq : ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ (p : projected_open T xs k b t →ₐ[ℂ] ℂ)
      (χ : central_planes C T xs k → slice_open T xs b d L t →ₐ[ℂ] ℂ)
      (g : ∀ P, AdicCompletion (RingHom.ker (χ P).toRingHom) (slice_open T xs b d L t) ≃ₐ[ℂ]
        MvPowerSeries (Option δ) ℂ),
      (∀ f, p (projected_class T xs k b t f) = aeval (b 0) f) ∧
      Function.Injective χ ∧
      (∀ y : slice_open T xs b d L t →ₐ[ℂ] ℂ, y.comp (open_pullback T xs b d L t) = p ↔
        ∃ P, χ P = y) ∧
      ∀ i P, g P (of _ _ (open_pullback T xs b d L t (projected_class T xs k b t (W i)))) =
        MvPowerSeries.X i := by
  obtain ⟨p,F,χ,hp',hF,hχ,hi,hf⟩ := character_fibre hp hk h₂ he ht hc h hr d
  have hl (P : central_planes C T xs k) : separates_plane P.val L :=
    h.centre hr P.val ((incidence_zero ht).mpr P.prop)
  choose g hg using fun P : central_planes C T xs k ↦
    completed_branch_model hp hk h₂ he ht hc P.prop (hl P) (hF P).1 (hF P).2 (hχ P) hq hw
  exact ⟨p,χ,g,hp',hi,hf,fun i P ↦ hg P i⟩

end BMSZ.Orbit.Eigenflag
