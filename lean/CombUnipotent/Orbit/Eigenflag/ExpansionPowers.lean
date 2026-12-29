import CombUnipotent.Orbit.Eigenflag.ExpandAtZero
import CombUnipotent.Orbit.Eigenflag.CompletionPowers
import CombUnipotent.Orbit.Eigenflag.TransportPowers

/-! # Expansion preserves every quotient by a power of the variables -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {P : Set (MvPolynomial σ K)}
  {W : τ → MvPolynomial σ K} {z : σ → MvPowerSeries τ K}

open AdicCompletion

theorem expansion_map (p : MvPolynomial σ K) :
    expand_at_zero σ K p = algebraMap (MvPolynomial σ K) (MvPowerSeries σ K) p := by
  let g := IsScalarTower.toAlgHom K (MvPolynomial σ K) (MvPowerSeries σ K)
  have h : expand_at_zero σ K = g := by
    apply MvPolynomial.algHom_ext
    intro i
    exact (MvPolynomial.aeval_X X i).trans (MvPolynomial.coe_X i).symm
  exact DFunLike.congr_fun h p

theorem expansion_powers [Finite σ] :
    agrees_mod_powers (MvPolynomial.idealOfVars σ K) (expand_at_zero σ K).toRingHom := by
  refine agrees_mod_powers.transport (toAdicCompletionAlgEquiv σ K).toRingEquiv ?_
    (completion_powers (MvPolynomial.fg_idealOfVars σ K))
  intro a
  change toAdicCompletionAlgEquiv σ K (expand_at_zero σ K a) = _
  rw [expansion_map,AlgEquiv.commutes]

theorem expansion_ideal :
    (MvPolynomial.idealOfVars σ K).map (expand_at_zero σ K).toRingHom =
      (Ideal.span (Set.range X) : Ideal (MvPowerSeries σ K)) := by
  rw [MvPolynomial.idealOfVars,Ideal.map_span,← Set.range_comp]
  have h : (expand_at_zero σ K).toRingHom ∘ MvPolynomial.X = X := by
    funext i
    exact MvPolynomial.aeval_X _ _
  rw [h]

end BMSZ.Orbit.Eigenflag
