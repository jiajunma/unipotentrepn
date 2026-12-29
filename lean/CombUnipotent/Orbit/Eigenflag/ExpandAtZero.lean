import CombUnipotent.Orbit.Eigenflag.EquationChart

/-! # Polynomial equations and their dual-number solutions at zero -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {P : Set (MvPolynomial σ K)}
  {W : τ → MvPolynomial σ K} {z : σ → MvPowerSeries τ K}

/-- Interpret polynomial coordinates as formal coordinates. -/
def expand_at_zero (σ K : Type*) [Field K] :
    MvPolynomial σ K →ₐ[K] MvPowerSeries σ K := MvPolynomial.aeval X

theorem expand_apply (u : MvPowerSeries σ K →ₐ[K] B) (r : MvPolynomial σ K) :
    u (expand_at_zero σ K r) = MvPolynomial.aeval (fun i ↦ u (X i)) r :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval X u) r

theorem expand_point (r : MvPolynomial σ K) :
    constantCoeff (expand_at_zero σ K r) = MvPolynomial.aeval (fun _ ↦ (0:K)) r := by
  change origin σ K _ = _
  rw [expand_apply]
  exact congrArg (fun t : σ → K ↦ MvPolynomial.aeval t r) (funext constantCoeff_X)

theorem expand_solution [Finite σ] (hz : ∀ i, constantCoeff (z i) = 0) (r : MvPolynomial σ K) :
    centered_subst z hz (expand_at_zero σ K r) = MvPolynomial.aeval z r := by
  simp only [expand_apply,centered_subst_X]

/-- Ordinary evaluation of the polynomial equations in dual
numbers with each centered variable reducing to zero. -/
def polynomial_velocity (P : Set (MvPolynomial σ K)) (a : σ → TrivSqZeroExt K K) : Prop :=
  (∀ i, (a i).fst = 0) ∧ ∀ r ∈ P, MvPolynomial.aeval a r = 0

theorem polynomial_velocity_of_dual {u : MvPowerSeries σ K →ₐ[K] TrivSqZeroExt K K}
    (hu : solves_dual (expand_at_zero σ K '' P) u) :
    polynomial_velocity P (fun i ↦ u (X i)) := by
  refine ⟨fun i ↦ (hu.1 _).trans (constantCoeff_X i),fun r hr ↦ ?_⟩
  rw [← expand_apply]
  exact hu.2 _ ⟨r,hr,rfl⟩

end BMSZ.Orbit.Eigenflag
