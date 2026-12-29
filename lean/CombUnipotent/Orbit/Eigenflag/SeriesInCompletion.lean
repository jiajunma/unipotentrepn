import CombUnipotent.Orbit.Eigenflag.FixedSeries

/-! # Lifting common classes to a power series homomorphism -/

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

variable {I : Ideal A}

/-- Send the formal variables to chosen ordinary elements in the
ideal of completion. -/
theorem series_in_completion [Finite σ] (K : Type*) [Field K] [Algebra K A]
    {w : σ → A} (hw : ∀ i, w i ∈ I) :
    ∃ g : MvPowerSeries σ K →ₐ[K] AdicCompletion I A,
      ∀ i, g (X i) = of I A (w i) := by
  let J := MvPolynomial.idealOfVars σ K
  let p : MvPolynomial σ K →ₐ[K] A := MvPolynomial.aeval w
  have hj : J.map p.toRingHom ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change p (MvPolynomial.X i) ∈ I
    rw [show p (MvPolynomial.X i) = w i from MvPolynomial.aeval_X w i]
    exact hw i
  obtain ⟨u,hu⟩ := realize_residues hj
  have hk (r : K) : u (algebraMap K _ r) = algebraMap K _ r := by
    rw [AdicCompletion.algebraMap_apply,AdicCompletion.algebraMap_apply,hu.of]
    exact congrArg _ (p.commutes r)
  let v : AdicCompletion J (MvPolynomial σ K) →ₐ[K] AdicCompletion I A :=
    { u with commutes' := hk }
  have : IsAdicComplete (J.map (expand_at_zero σ K).toRingHom) (MvPowerSeries σ K) := by
    rw [show J = MvPolynomial.idealOfVars σ K from rfl,expansion_ideal]
    infer_instance
  obtain ⟨e,he⟩ := algebra_completion (u := expand_at_zero σ K) expansion_powers
  refine ⟨v.comp e.symm.toAlgHom,fun i ↦ ?_⟩
  have hx : e (of _ _ (MvPolynomial.X i)) = X i :=
    (he _).trans (MvPolynomial.aeval_X _ _)
  change u (e.symm (X i)) = _
  rw [← hx,e.symm_apply_apply,hu.of]
  exact congrArg _ (MvPolynomial.aeval_X w i)

end BMSZ.Orbit.Eigenflag
