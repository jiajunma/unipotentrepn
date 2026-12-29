import CombUnipotent.Orbit.Eigenflag.SeriesOrigin

/-! # Completeness at the rational origin in finitely many variables -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

/-- In finitely many variables the point ideal is generated
by the variables, even as an ordinary algebraic ideal. -/
theorem origin_ker [Finite σ] :
    RingHom.ker (origin σ K).toRingHom =
      (Ideal.span (Set.range X) : Ideal (MvPowerSeries σ K)) := by
  let e := toAdicCompletionAlgEquiv σ K
  let u := e.symm.toAlgHom.toRingHom
  let v := algebraMap (MvPolynomial σ K) (AdicCompletion (MvPolynomial.idealOfVars σ K)
    (MvPolynomial σ K))
  apply le_antisymm
  · intro a ha
    have he : (MvPolynomial.idealOfVars σ K).map (u.comp v) ≤
        Ideal.span (Set.range X) := by
      rw [Ideal.map_le_iff_le_comap]
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change e.symm (algebraMap (MvPolynomial σ K) _ (MvPolynomial.X i)) ∈
        (Ideal.span (Set.range X) : Ideal (MvPowerSeries σ K))
      rw [AlgEquiv.commutes]
      exact Ideal.subset_span ⟨i,MvPolynomial.coe_X i |>.symm⟩
    apply he
    rw [← Ideal.map_map]
    have h := Ideal.mem_map_of_mem u (origin_image (σ := σ) (K := K) (a := a) ha)
    change e.symm (e a) ∈ ((MvPolynomial.idealOfVars σ K).map v).map u at h
    rwa [e.symm_apply_apply] at h
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact constantCoeff_X _

theorem origin_complete [Finite σ] :
    IsAdicComplete (RingHom.ker (origin σ K).toRingHom) (MvPowerSeries σ K) := by
  rw [origin_ker]
  infer_instance

end BMSZ.Orbit.Eigenflag
