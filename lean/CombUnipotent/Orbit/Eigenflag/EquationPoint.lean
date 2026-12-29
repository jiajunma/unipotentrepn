import CombUnipotent.Orbit.Eigenflag.PolynomialCompletion

/-! # The centered equation ideal determines a rational point -/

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

theorem variables_test [Finite σ] (p : MvPolynomial σ K) :
    p ∈ MvPolynomial.idealOfVars σ K ↔ MvPolynomial.aeval (fun _ ↦ (0:K)) p = 0 := by
  rw [← expand_point]
  have he := (expansion_powers (σ := σ) (K := K)).1 1 p
  rw [pow_one,pow_one,expansion_ideal,← origin_ker] at he
  refine ⟨fun h ↦ ?_,he⟩
  have hm := Ideal.mem_map_of_mem (expand_at_zero σ K).toRingHom h
  rw [expansion_ideal,← origin_ker] at hm
  exact hm

/-- The formal solution identifies the defining ideal of the
completion with the point ideal of the polynomial equation ring. -/
theorem equation_point [Finite σ] (hz : ∀ i, constantCoeff (z i) = 0)
    (he : ∀ a ∈ P, MvPolynomial.aeval z a = 0) :
    ∃ q : MvPolynomial σ K ⧸ Ideal.span P →ₐ[K] K, variable_ideal P = RingHom.ker q.toRingHom ∧
      ∀ a, q (Ideal.Quotient.mk _ a) = MvPolynomial.aeval (fun _ ↦ (0:K)) a := by
  let r : MvPolynomial σ K →ₐ[K] K := MvPolynomial.aeval (fun _ ↦ (0:K))
  have hr : Ideal.span P ≤ RingHom.ker r.toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    change MvPolynomial.aeval (fun _ ↦ (0:K)) a = 0
    rw [← expand_point]
    change origin σ K _ = _
    rw [← series_point ((origin τ K).comp (centered_subst z hz)),AlgHom.comp_apply,
      expand_solution,he _ ha,_root_.map_zero]
  let q := Ideal.Quotient.liftₐ (Ideal.span P) r (fun _ h ↦ hr h)
  refine ⟨q,?_,fun _ ↦ rfl⟩
  apply le_antisymm
  · rw [variable_ideal,Ideal.map_le_iff_le_comap]
    exact fun a ha ↦ (variables_test a).mp ha
  · intro y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.mem_map_of_mem _ ((variables_test a).mpr hy)

end BMSZ.Orbit.Eigenflag
