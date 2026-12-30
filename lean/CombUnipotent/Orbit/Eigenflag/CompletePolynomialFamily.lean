import CombUnipotent.Orbit.Eigenflag.CompletePolynomialModel
import CombUnipotent.Orbit.Eigenflag.ResidueMap

/-! # Extending an ordinary polynomial family to the completed source -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {I : Ideal A} {σ : Type*} [Finite σ]

/-- A pointed polynomial family induces the corresponding
series-valued map on the adic completion of its source. -/
theorem complete_polynomial_family (f : A →ₐ[K] MvPolynomial σ K)
    (h : I.map f.toRingHom ≤ MvPolynomial.idealOfVars σ K) :
    ∃ v : AdicCompletion I A →ₐ[K] MvPowerSeries σ K,
      ∀ a, v (of I A a) = expand_at_zero σ K (f a) := by
  obtain ⟨u,hu⟩ := realize_residues h
  have hc (c : K) : u (algebraMap K _ c) = algebraMap K _ c := by
    rw [AdicCompletion.algebraMap_apply,AdicCompletion.algebraMap_apply,hu.of]
    exact congrArg _ (f.commutes c)
  let v : AdicCompletion I A →ₐ[K] AdicCompletion (MvPolynomial.idealOfVars σ K)
      (MvPolynomial σ K) := { u with commutes' := hc }
  have : IsAdicComplete ((MvPolynomial.idealOfVars σ K).map
      (expand_at_zero σ K).toRingHom) (MvPowerSeries σ K) := by
    rw [expansion_ideal]
    infer_instance
  obtain ⟨e,he⟩ := algebra_completion (u := expand_at_zero σ K) expansion_powers
  refine ⟨e.toAlgHom.comp v,fun a ↦ ?_⟩
  change e (u (of I A a)) = _
  rw [hu.of,he]
  rfl

end BMSZ.Orbit.Eigenflag
