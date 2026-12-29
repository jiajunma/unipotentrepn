import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import CombUnipotent.Orbit.Eigenflag.FormalCoordinates

/-! # The formal inverse test for power series coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

/-- The formal inverse criterion in finitely many variables,
including the empty set of variables. -/
theorem series_inverse [Finite σ] {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K}
    (hu : (origin σ K).comp u = origin σ K)
    (h : tangent_injective (origin σ K) u) :
    ∃ e : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K, e.toAlgHom = u := by
  have := origin_complete (σ := σ) (K := K)
  exact ⟨AlgEquiv.ofBijective u (endomorphism_inverse hu h),rfl⟩

/-- A formal chart on a complete algebra, tested using a map
back to the power series ring and the two tangent maps. -/
theorem series_coordinates [Finite σ] [IsNoetherianRing B]
    [IsAdicComplete (RingHom.ker p.toRingHom) B]
    {F : MvPowerSeries σ K →ₐ[K] B} {G : B →ₐ[K] MvPowerSeries σ K}
    (hf : p.comp F = origin σ K) (hg : (origin σ K).comp G = p)
    (h : tangent_injective p F)
    (h' : tangent_injective (origin σ K) (G.comp F)) :
    ∃ e : MvPowerSeries σ K ≃ₐ[K] B, e.toAlgHom = F := by
  have := origin_complete (σ := σ) (K := K)
  exact coordinate_isomorphism hf hg h h'

end BMSZ.Orbit.Eigenflag
