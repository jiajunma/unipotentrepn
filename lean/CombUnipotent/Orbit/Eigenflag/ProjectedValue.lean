import CombUnipotent.Orbit.Eigenflag.RegularExpansion

/-! # First variation of a projected formal solution -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {v : U ≃ₗ[ℂ] (τ → ℂ)} {F : E → U} {S : Set U}

/-- The projected family has the indicated first variation on
centered local points over the dual numbers. -/
def first_variation (e : E ≃ₗ[ℂ] (σ → ℂ)) (F D : E → E) : Prop :=
  ∀ a : σ → TrivSqZeroExt ℂ ℂ, local_point a → (∀ i, (a i).fst = 0) →
    ∀ i, rational_value e a (fun y ↦ e (F y) i) (0,e (D (affine_direction e a)) i)

theorem projected_value {p : U →ₗ[ℂ] E} {W : σ → MvPolynomial τ ℂ}
    (hw : linear_model v e p W) {z : τ → MvPowerSeries σ ℂ}
    (hz : ∀ i, rational_value e MvPowerSeries.X (fun y ↦ v (F y) i) (z i))
    (u : MvPowerSeries σ ℂ →ₐ[ℂ] R) (i : σ) :
    rational_value e (fun j ↦ u (MvPowerSeries.X j))
      (fun y ↦ e (p (F y)) i) (u (aeval z (W i))) := by
  have hm := rational_value.substitute (F := fun y ↦ v (F y)) hz (W i)
  exact (hm.congr (g := fun y ↦ e (p (F y)) i)
    (near_zero.all (fun y ↦ hw i (F y)))).map u

theorem variation_on_series {p : U →ₗ[ℂ] E} {W : σ → MvPolynomial τ ℂ}
    (hw : linear_model v e p W) {z : τ → MvPowerSeries σ ℂ}
    (hz : ∀ i, rational_value e MvPowerSeries.X (fun y ↦ v (F y) i) (z i))
    {D : E → E} (hd : first_variation e (fun y ↦ p (F y)) D)
    {u : MvPowerSeries σ ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ}
    (hu : ∀ x, (u x).fst = origin σ ℂ x) (i : σ) :
    u (aeval z (W i)) =
      (0,e (D (affine_direction e (fun j ↦ u (MvPowerSeries.X j)))) i) := by
  have ha := (local_point.series σ).map u
  exact rational_value.unique ha (projected_value hw hz u i)
    (hd _ ha (fun j ↦ (hu _).trans (MvPowerSeries.constantCoeff_X j)) i)

end BMSZ.Orbit.Eigenflag
