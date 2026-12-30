import CombUnipotent.Orbit.Eigenflag.CompletedPointAgreement
import CombUnipotent.Orbit.Eigenflag.CompletionPointed
import CombUnipotent.Orbit.Eigenflag.ExpansionPowers
import CombUnipotent.Orbit.Eigenflag.CompleteTarget

/-! # Agreement on all series from agreement on variables -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {I : Ideal A} {σ : Type*} [Finite σ]

open MvPowerSeries

/-- Maps out of a finite-variable series ring into a ring
separated at a rational point agree if they agree on variables. -/
theorem series_agreement (p : A →ₐ[K] K) [IsHausdorff (RingHom.ker p.toRingHom) A]
    {g l : MvPowerSeries σ K →ₐ[K] A} (h : ∀ i, g (X i) = l (X i)) : g = l := by
  have : IsAdicComplete ((MvPolynomial.idealOfVars σ K).map
      (expand_at_zero σ K).toRingHom) (MvPowerSeries σ K) := by
    rw [expansion_ideal]
    infer_instance
  obtain ⟨e,he⟩ := algebra_completion (u := expand_at_zero σ K) expansion_powers
  have hf := MvPolynomial.fg_idealOfVars σ K
  have hc : g.comp e.toAlgHom = l.comp e.toAlgHom := by
    refine completed_point_agreement hf (completion_pointed hf p _) (completion_pointed hf p _) ?_
    intro a
    change g (e (of _ _ a)) = l (e (of _ _ a))
    rw [he,expand_apply,expand_apply,_root_.funext h]
  apply AlgHom.ext
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  exact DFunLike.congr_fun hc x

end BMSZ.Orbit.Eigenflag
