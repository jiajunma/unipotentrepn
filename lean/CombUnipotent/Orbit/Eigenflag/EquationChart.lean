import CombUnipotent.Orbit.Eigenflag.EquationTangent

/-! # The unreduced formal graph at a pointed system of equations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {E : Set (MvPowerSeries σ K)}
  {w : τ → MvPowerSeries σ K} {z : σ → MvPowerSeries τ K}

/-- The formal graph criterion. A family solving the equations
with independent first-order coordinates supplies the return map.
The tangent test uses the given equations without reduction. -/
theorem equation_chart [Finite σ] [Finite τ] (hw : ∀ i, constantCoeff (w i) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0)
    (he : ∀ a ∈ E, centered_subst z hz a = 0)
    (ht : ∀ u v, solves_dual E u → solves_dual E v →
      (∀ i, u (w i) = v (w i)) → ∀ j, u (X j) = v (X j))
    (hr : ∀ u v : MvPowerSeries τ K →ₐ[K] TrivSqZeroExt K K,
      (∀ a, (u a).fst = origin τ K a) → (∀ a, (v a).fst = origin τ K a) →
      (∀ i, u (centered_subst z hz (w i)) = v (centered_subst z hz (w i))) →
      ∀ j, u (X j) = v (X j)) :
    ∃ e : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries σ K ⧸ Ideal.span E,
      ∀ i, e (X i) = Ideal.Quotient.mkₐ K (Ideal.span E) (w i) := by
  let F := (Ideal.Quotient.mkₐ K (Ideal.span E)).comp (centered_subst w hw)
  let G := through_equations (centered_subst z hz) he
  let q := (origin τ K).comp G
  have : IsNoetherianRing (MvPowerSeries σ K ⧸ Ideal.span E) :=
    isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.mk_surjective (I := Ideal.span E))
  have hq := equations_complete q
  have hb : tangent_injective (origin τ K) (G.comp F) := by
    have hg : G.comp F = (centered_subst z hz).comp (centered_subst w hw) := by
      unfold G F
      rw [← AlgHom.comp_assoc,through_equations_comp he]
    rw [hg]
    intro u v hu hv e
    refine series_tangent hu hv (fun j ↦ congrArg TrivSqZeroExt.snd (hr _ _ hu hv ?_ j))
    intro i
    simpa only [AlgHom.comp_apply,centered_subst_X] using DFunLike.congr_fun e (X i)
  obtain ⟨e,he'⟩ := series_coordinates (series_point (q.comp F)) (show (origin τ K).comp G = q
    from rfl) (tangent_coordinates_quotient q hw ht) hb
  refine ⟨e,fun i ↦ ?_⟩
  change e.toAlgHom (X i) = _
  rw [he']
  exact congrArg (Ideal.Quotient.mkₐ K (Ideal.span E)) (centered_subst_X hw i)

end BMSZ.Orbit.Eigenflag
