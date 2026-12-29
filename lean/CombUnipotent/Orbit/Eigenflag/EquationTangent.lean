import CombUnipotent.Orbit.Eigenflag.FormalEquations
import CombUnipotent.Orbit.Eigenflag.SeriesTangent

/-! # Testing the quotient tangent on the actual equation set -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {E : Set (MvPowerSeries σ K)}
  {w : τ → MvPowerSeries σ K} {z : σ → MvPowerSeries τ K}

theorem quotient_solves
    {q : MvPowerSeries σ K ⧸ Ideal.span E →ₐ[K] K}
    {u : MvPowerSeries σ K ⧸ Ideal.span E →ₐ[K] TrivSqZeroExt K K}
    (hu : ∀ a, (u a).fst = q a) :
    solves_dual E (u.comp (Ideal.Quotient.mkₐ K (Ideal.span E))) := by
  constructor
  · intro a
    rw [AlgHom.comp_apply,hu]
    exact DFunLike.congr_fun (series_point (q.comp (Ideal.Quotient.mkₐ K (Ideal.span E)))) a
  · intro a ha
    rw [AlgHom.comp_apply]
    have he : Ideal.Quotient.mkₐ K (Ideal.span E) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ha)
    rw [he,map_zero]

/-- Separating the dual solutions suffices to check the
injection on the tangent space of the formal quotient. -/
theorem tangent_coordinates_quotient [Finite σ] [Finite τ]
    (q : MvPowerSeries σ K ⧸ Ideal.span E →ₐ[K] K)
    (hw : ∀ i, constantCoeff (w i) = 0)
    (h : ∀ u v, solves_dual E u → solves_dual E v →
      (∀ i, u (w i) = v (w i)) → ∀ j, u (X j) = v (X j)) :
    tangent_injective q ((Ideal.Quotient.mkₐ K (Ideal.span E)).comp
      (centered_subst w hw)) := by
  intro u v hu hv e
  have h₁ := quotient_solves hu
  have h₂ := quotient_solves hv
  apply Ideal.Quotient.algHom_ext K
  refine series_tangent h₁.1 h₂.1 (fun j ↦ congrArg TrivSqZeroExt.snd (h _ _ h₁ h₂ ?_ j))
  intro i
  have he := DFunLike.congr_fun e (X i)
  simp only [AlgHom.comp_apply,centered_subst_X] at he
  exact he

end BMSZ.Orbit.Eigenflag
