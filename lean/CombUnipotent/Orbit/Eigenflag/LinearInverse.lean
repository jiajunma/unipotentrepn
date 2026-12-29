import CombUnipotent.Orbit.Eigenflag.SeriesTangent

/-! # The inverse test from the linear part on coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

/-- An injective linear part on coordinates suffices for
invertibility of a pointed power series substitution. -/
theorem series_linear_inverse [Finite σ]
    {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K}
    (hu : (origin σ K).comp u = origin σ K)
    (L : (σ → K) →ₗ[K] (σ → K)) (hl : Function.Injective L)
    (h : ∀ v : MvPowerSeries σ K →ₐ[K] TrivSqZeroExt K K,
      (∀ a, (v a).fst = origin σ K a) →
      L (fun i ↦ (v (X i)).snd) = fun i ↦ (v (u (X i))).snd) :
    ∃ e : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K, e.toAlgHom = u := by
  apply series_inverse hu
  intro v w hv hw e
  refine series_tangent hv hw (congrFun (hl ?_))
  rw [h v hv,h w hw]
  exact congrArg (fun t : MvPowerSeries σ K →ₐ[K] TrivSqZeroExt K K ↦
    fun i ↦ (t (X i)).snd) e

end BMSZ.Orbit.Eigenflag
