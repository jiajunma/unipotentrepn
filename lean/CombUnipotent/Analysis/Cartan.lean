import CombUnipotent.Analysis.Growth
import CombUnipotent.Analysis.Oscillator

/-!
# Cartan integration for a bounded input

The data consist of a radial Jacobian and the standard Harish-Chandra bounds.
The multiplier A below is uniform in the Cartan variables. In an application
it can be the product of the four continuous seminorms on the vectors.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

variable {n m l : ℕ} {a b c ν ν' μ N N' N'' D δ : ℝ}
  {Ξ : Coord n → ℝ} {Ξ' J' F : Coord m → ℝ} {J : Coord n → ℝ}

/-- A chamber density extended by zero. -/
structure Density (a b ν : ℝ) (J : Coord n → ℝ) where
  nonneg : ∀ t, 0 ≤ J t
  C : ℝ
  pos : 0 < C
  upper : ∀ t, J t ≤ C * exp (2 * rho a b ν t)

/-- Normalized majorant on the source of a theta lift. -/
structure Input (c b ν' μ : ℝ) (Ξ' J' F : Coord m → ℝ) where
  hc : 0 < c
  H : HC (c / 2) b ν' Ξ'
  jac : Density (c / 2) b ν' J'
  nonneg : ∀ r, 0 ≤ F r
  bounded : IsBounded c μ Ξ' F

theorem Input.bound (X : Input c b ν' μ Ξ' J' F) :
    ExpBound (fun r ↦ growth (c / 2) b ν' μ r + 2 * rho (c / 2) b ν' r)
      (fun r ↦ F r * J' r) := by
  obtain ⟨C, k, hp, h⟩ := (isBounded_iff X.hc.le X.H).mp X.bounded
  refine ⟨C * X.jac.C, k, mul_pos hp X.jac.pos, ?_⟩
  intro r
  refine (mul_le_mul (h r) (X.jac.upper r) (X.jac.nonneg r)
    ((X.nonneg r).trans (h r))).trans_eq ?_
  rw [exp_add]
  ring

/-- Growth bound on the absolute integral, uniformly for all vector factors.
The formula also applies to the integral defining the pairing by putting t = 0. -/
theorem cartan_lift (X : Input c b ν' μ Ξ' J' F) (H : HC (c / 2) b ν Ξ)
    (hb : 0 ≤ b) (hδ : b = c / 2 * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (N' : ℝ) :
    ∃ G : Coord n → ℝ, (∀ t, 0 < G t) ∧ IsBounded c (N' - ν - loss δ D) Ξ G ∧
      ∀ (A : ℝ) (_ : 0 ≤ A) (t : Coord n) (f : Coord m → ℂ),
        AEStronglyMeasurable f volume →
        (∀ r, ‖f r‖ ≤ A * exp (joint (c / 2) b N N' t r) * (F r * J' r)) →
        Integrable f ∧ (∫ r, ‖f r‖) ≤ A * G t ∧ ‖∫ r, f r‖ ≤ A * G t := by
  have ha : 0 < c / 2 := half_pos X.hc
  obtain ⟨C, k, hp, h⟩ := X.bound
  let R := radialConst k m (c / 2 * D)
  have hr : 0 < R := radialConst_pos _ _ _
  let G := fun t : Coord n ↦ C * R * poly ((k + 1) * m) t *
    exp (growth (c / 2) b ν (N' - ν - loss δ D) t)
  refine ⟨G, fun t ↦ ?_, (isBounded_iff X.hc.le H).mpr
    ⟨C * R, (k + 1) * m, mul_pos hp hr, fun _ ↦ le_rfl⟩, ?_⟩
  · have hmt := mass_nonneg t
    unfold G poly
    positivity
  intro A hA t f hf hF
  have he := lift_absolute (ν := ν) (N' := N') f hf k t ha hb hδ hD hd
    (mul_nonneg hA hp.le) (fun r ↦ (hF r).trans <|
      (mul_le_mul_of_nonneg_left (h r) (mul_nonneg hA (exp_pos _).le)).trans_eq (by
        simp only [exp_add]; ring))
  have hI : (∫ r, ‖f r‖) ≤ A * G t := he.2.trans_eq (by unfold G R; ring)
  exact ⟨he.1, hI, (norm_integral_le_integral_norm _).trans hI⟩

/-- The radial form of (7.8) before either order of integration. The extra
factor for the second oscillator is its one-variable estimate. -/
theorem cartan_double (X : Input c b ν' μ Ξ' J' F) (Y : Density (c / 2) b ν J)
    (hb : 0 ≤ b) (hδ : b = c / 2 * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (he : loss δ D < N' + N'' - 2 * ν)
    (A : ℝ) (hA : 0 ≤ A) (f : Coord n → Coord m → ℂ)
    (hf : StronglyMeasurable (Function.uncurry f))
    (hF : ∀ t r, ‖f t r‖ ≤ A * exp (joint (c / 2) b N N' t r) * (F r * J' r) *
      exp (-(c / 2) * N'' * mass t) * J t) :
    Integrable (Function.uncurry f) (volume.prod volume) ∧
      (∫ t, ∫ r, f t r) = ∫ r, ∫ t, f t r := by
  obtain ⟨C, k, hp, h⟩ := X.bound
  refine double_absolute f hf k 0 (half_pos X.hc) hb hδ hD hd
    (mul_nonneg (mul_nonneg hA hp.le) Y.pos.le) he ?_
  intro t r
  have hm := mul_le_mul_of_nonneg_left (h r) (mul_nonneg hA
    (exp_pos (joint (c / 2) b N N' t r)).le)
  have hm' := mul_le_mul_of_nonneg_right hm (exp_pos (-(c / 2) * N'' * mass t)).le
  refine (hF t r).trans ((mul_le_mul hm' (Y.upper t) (Y.nonneg t)
    ((mul_nonneg (mul_nonneg (mul_nonneg hA (exp_pos _).le)
      (mul_nonneg (X.nonneg _) (X.jac.nonneg _))) (exp_pos _).le).trans hm')).trans_eq ?_)
  simp only [sub_eq_add_neg, neg_mul, exp_add, poly, pow_zero]
  ring

/-- Dilation with compact factors. The model supplies the weights and the phase,
with no decay hypothesis on its coefficients. -/
def InModel {K : Type*} (A : K → Model l →ₗ[ℝ] Model l) (u v : Model l)
    (c N N' : ℝ) (t : Coord n) (r : Coord m) (ω : ℂ) :=
  ∃ (w : Coord l) (z : ℂ) (k k' : K), ∑ i, w i = weightSum c N N' t r ∧ ‖z‖ = 1 ∧
    ω = ∫ x, schrodinger w z (A k u) (A k' v) x

/-- The corrected growth assertion of Proposition 6.12 (JAMS, p. 36) on
decomposable tensors. The controlling function and seminorms are independent
of all four vectors. The Jacobian is included in this integral. -/
theorem model_lift {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : K → Model l →ₗ[ℝ] Model l)
    (hA : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (X : Input c (c ^ 2) ν' μ Ξ' J' F) (H : HC (c / 2) (c ^ 2) ν Ξ)
    (hD : D = μ + N - ν') (hd : 0 < D) (N' : ℝ) :
    ∃ (G : Coord n → ℝ) (P Q : Seminorm ℝ (Model l)),
      (∀ t, 0 < G t) ∧ IsBounded c (N' - ν - loss (2 * c) D) Ξ G ∧
      Continuous P ∧ Continuous Q ∧
      ∀ (u v : Model l) (B : ℝ) (_ : 0 ≤ B) (t : Coord n) (coeff ω : Coord m → ℂ),
        (∀ r, ‖coeff r‖ ≤ B * F r) → (∀ r, InModel A u v c N N' t r (ω r)) →
        AEStronglyMeasurable (fun r ↦ coeff r * ω r * (J' r : ℂ)) volume →
        Integrable (fun r ↦ coeff r * ω r * (J' r : ℂ)) ∧
          (∫ r, ‖coeff r * ω r * (J' r : ℂ)‖) ≤ B * P u * Q v * G t := by
  obtain ⟨G, hg, hgb, hi⟩ := cartan_lift X H (sq_nonneg c)
    (show c ^ 2 = c / 2 * (2 * c) by ring) hD hd N'
  obtain ⟨P, Q, hp, hq, hω⟩ := oscillator_bound (n := n) (m := m) A hA
  refine ⟨G, P, Q, hg, hgb, hp, hq, ?_⟩
  intro u v B hB t coeff ω hcoeff hmod hf
  have h (r : Coord m) : ‖coeff r * ω r * (J' r : ℂ)‖ ≤ B * P u * Q v *
      exp (joint (c / 2) (c ^ 2) N N' t r) * (F r * J' r) := by
    obtain ⟨w, z, k, k', hw, hz, hwz⟩ := hmod r
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (X.jac.nonneg r), hwz]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hcoeff r) (hω t r w hw z hz k k' u v)
      (norm_nonneg _) (mul_nonneg hB (X.nonneg r))) (X.jac.nonneg r)).trans_eq (by ring)
  have hf' := hi _ (mul_nonneg (mul_nonneg hB (apply_nonneg P u)) (apply_nonneg Q v)) t _ hf h
  exact ⟨hf'.1, hf'.2.1⟩

end BMSZ.Analysis
