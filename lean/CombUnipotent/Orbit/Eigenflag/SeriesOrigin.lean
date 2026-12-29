import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # The constant term and the ideal of the formal origin -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

/-- The origin of a power series ring as a rational point. -/
def origin (σ K : Type*) [Field K] : MvPowerSeries σ K →ₐ[K] K where
  __ := constantCoeff
  commutes' a := by simp [MvPowerSeries.algebraMap_apply]

/-- A series with zero constant term maps into the extended
ideal of variables under the polynomial completion equivalence.
This follows by reducing the total truncation at degree one. -/
theorem origin_image [Finite σ] {a : MvPowerSeries σ K} (ha : constantCoeff a = 0) :
    toAdicCompletion σ K a ∈ (MvPolynomial.idealOfVars σ K).map
      (algebraMap (MvPolynomial σ K) (AdicCompletion (MvPolynomial.idealOfVars σ K)
        (MvPolynomial σ K))) := by
  have h := AdicCompletion.pow_smul_top_eq_ker_eval
    (n := 1) (M := MvPolynomial σ K) (MvPolynomial.fg_idealOfVars σ K)
  conv_lhs at h => rw [pow_one,Ideal.smul_top_eq_map]
  apply h.ge
  rw [LinearMap.mem_ker,AdicCompletion.eval_apply,toAdicCompletion_apply_eq_mk_truncTotal,
    Ideal.Quotient.eq_zero_iff_mem,Ideal.smul_eq_mul,Ideal.mul_top,
    MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_truncTotal a hx,(Finsupp.degree_eq_zero_iff x).mp (Nat.lt_one_iff.mp hx)]
  exact ha

end BMSZ.Orbit.Eigenflag
