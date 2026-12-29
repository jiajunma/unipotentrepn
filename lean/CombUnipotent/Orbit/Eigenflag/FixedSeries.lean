import CombUnipotent.Orbit.Eigenflag.RegularChart
import CombUnipotent.Orbit.Eigenflag.CommonSection

/-! # Algebra endomorphisms fixing the variables fix all power series -/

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

/-- A substitution which fixes the variables fixes every
polynomial. -/
theorem fixed_polynomials {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K}
    (hu : ∀ i, u (X i) = X i) (p : MvPolynomial σ K) :
    u (expand_at_zero σ K p) = expand_at_zero σ K p := by
  rw [expand_apply]
  exact congrArg (fun z ↦ MvPolynomial.aeval z p) (funext hu)

/-- The same uniqueness holds on series. There is no separate
continuity hypothesis on the algebra homomorphism. -/
theorem fixed_series [Finite σ] {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K}
    (hu : ∀ i, u (X i) = X i) (b : MvPowerSeries σ K) : u b = b := by
  let J := (MvPolynomial.idealOfVars σ K).map (expand_at_zero σ K).toRingHom
  have hj : J = Ideal.span (Set.range X) := expansion_ideal
  have : IsAdicComplete J (MvPowerSeries σ K) := by rw [hj]; infer_instance
  have hv : J.map u.toRingHom ≤ J := by
    rw [Ideal.map_le_iff_le_comap,hj]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change u (X i) ∈ (Ideal.span (Set.range X) : Ideal (MvPowerSeries σ K))
    rw [hu]
    exact Ideal.subset_span (Set.mem_range_self i)
  apply (ofAlgEquiv J).injective
  rw [ofAlgEquiv_apply,ofAlgEquiv_apply]
  apply ext_evalₐ
  intro n
  rw [evalₐ_of,evalₐ_of]
  obtain ⟨p,hp⟩ := expansion_powers.2 n (Ideal.Quotient.mk (J^n) b)
  change Ideal.Quotient.mk (J^n) (expand_at_zero σ K p) = _ at hp
  have he : u (expand_at_zero σ K p - b) ∈ J^n := by
    apply Ideal.pow_right_mono hv n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem u.toRingHom (Ideal.Quotient.eq.mp hp)
  rw [map_sub,fixed_polynomials hu,← Ideal.Quotient.eq] at he
  exact he.symm.trans hp

end BMSZ.Orbit.Eigenflag
