import CombUnipotent.Analysis.Consequences

/-!
# Both orders of integration in §7

The dimension N is the intermediate one. The split ambient group has
dimension N' + N''. We allow different compact factors and different
Schrödinger spaces for the two oscillator representations.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

variable {n m l l' : ℕ} {c b ν ν' μ N N' N'' δ D E : ℝ}

def pad (m : ℕ) (t : Coord n) : Coord (n + m) := Fin.append t (fun _ ↦ 0 : Coord m)

theorem mass_pad (m : ℕ) (t : Coord n) : mass (pad m t) = mass t := by
  rw [mass, Fin.sum_univ_add]
  simp [pad, mass]

theorem moment_pad (m : ℕ) (t : Coord n) : moment (pad m t) = moment t := by
  rw [moment, Fin.sum_univ_add]
  simp [pad, moment]

/-- Lemma 7.3, allowing both input exponents to have either sign. -/
theorem restricted_integral {G : Type*} [MeasurableSpace G] {dg : Measure G}
    {Ξ U J : Coord n → ℝ} {Ξ' V : Coord (n + m) → ℝ}
    (T : Cartan dg J) (Y : Density (c / 2) b ν J) (hc : 0 < c)
    (H : HC (c / 2) b ν Ξ) (H' : HC (c / 2) b (ν + N'') Ξ')
    (hU : IsBounded c μ Ξ U) (hV : IsBounded c ν' Ξ' V) (hv : ∀ t, 0 ≤ V t)
    (hd : -N'' < μ + ν') (f : G → ℂ) (hf : AEStronglyMeasurable f dg)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ g, ‖f g‖ ≤ A * (U (T.coord g) * V (pad m (T.coord g)))) :
    Integrable f dg := by
  have hb := restrict_bound hc.le H H' hV (pad m) (mass_pad m) (moment_pad m)
  apply haar_two T Y H hc hU hb (fun t ↦ hv _) (M := 0) (by linarith) f hf hA
  intro g
  simpa using h g

/-- All four convergence assertions in Proposition 7.4. The final inequality
is precisely Definition 7.2 with the corrected exponent for the lift of 1. -/
theorem double_criteria (hD : D = μ + N - ν') (hE : E = N' + N'' - 2 * ν)
    (hd : 0 < D) (he : 0 < E) (hs : δ < D + E) :
    ν' - N < μ ∧ ν - N'' < N' - ν - loss δ D ∧
    ν - (N' + N'') < -ν ∧ -N'' < μ + (N - (ν' + N'') - loss δ E) := by
  obtain ⟨h₁, h₂⟩ := Kind.both_orders hd he hs
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Lemma 7.11 with the two different conclusions separated. -/
theorem second_margin (N' N'' ν D δ e : ℝ) :
    (ν - N'' < N' - ν - loss δ D ↔ loss δ D < N' + N'' - 2 * ν) ∧
    (ν + e - N'' < N' - ν - loss δ D ↔ loss δ D + e < N' + N'' - 2 * ν) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- In (7.20) the half-difference κ is exactly the parameter of §10. -/
theorem Kind.kappa_eq (s : Kind) (N N' : ℝ) :
    (s.doubled N - 2 * N') / 2 = s.p₀ N N' := by
  cases s <;> simp [Kind.doubled, Kind.p₀] <;> ring

theorem Kind.hypothesis_10_1 (s : Kind) (N N' : ℝ) :
    -s.p₀ N N' - 1 = s.dual.nu N' - N + if s = .Cstar then 2 else 0 := by
  cases s <;> simp [Kind.p₀, Kind.nu, Kind.dual] <;> ring

/-- Application of (7.20), (7.22) and (10.1), with the actual growth terms. -/
theorem Kind.double_criteria_split (s : Kind)
    (hsize : N' + N'' = s.doubled N) (hμ : -(s.p₀ N N') - 1 < μ) :
    let D := μ + N - s.dual.nu N'
    let E := N' + N'' - 2 * s.nu N
    s.dual.nu N' - N < μ ∧
    s.nu N - N'' < N' - s.nu N - loss s.delta D ∧
    s.nu N - (N' + N'') < -s.nu N ∧
    -N'' < μ + (N - (s.dual.nu N' + N'') - loss s.delta E) := by
  obtain ⟨hd, he, hs⟩ := s.section_ten hμ
  apply double_criteria rfl rfl hd <;> rwa [hsize]

theorem joint_right_zero (a b N N' : ℝ) (t : Coord n) :
    joint a b N N' t (0 : Coord 0) = -a * N' * mass t := by
  simp [joint, mixed, mass]

variable {G G' K K' : Type*} [MeasurableSpace G] [MeasurableSpace G']
  {dg : Measure G} {dg' : Measure G'} [SFinite dg] [SFinite dg']
  [TopologicalSpace K] [CompactSpace K] [TopologicalSpace K'] [CompactSpace K']
  {Ξ : Coord n → ℝ} {Ξ' J' F : Coord m → ℝ} {J : Coord n → ℝ}

/-- Equation (7.8) directly from the two normal forms and the input bound.
No estimate on either oscillator coefficient is supplied as a hypothesis. -/
theorem double_model (X : Input c (c ^ 2) ν' μ Ξ' J' F)
    (Y : Density (c / 2) (c ^ 2) ν J) (H : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dg J) (T' : Cartan dg' J') (hmeas : Measurable F)
    (hD : D = μ + N - ν') (hE : E = N' + N'' - 2 * ν)
    (hd : 0 < D) (he : 0 < E) (hs : 2 * c < D + E)
    (A : K → Model l →ₗ[ℝ] Model l)
    (hA : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (A' : K' → Model l' →ₗ[ℝ] Model l')
    (hA' : Continuous fun p : Model l' × K' ↦ A' p.2 p.1)
    (u v : Model l) (u' v' : Model l') (coeff : G' → ℂ) (ω : G → G' → ℂ) (ω' : G → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hcoeff : ∀ g', ‖coeff g'‖ ≤ B * F (T'.coord g'))
    (hω : ∀ g g', InModel A u v c N N' (T.coord g) (T'.coord g') (ω g g'))
    (hω' : ∀ g, InModel A' u' v' c N N'' (T.coord g) (0 : Coord 0) (ω' g))
    (hf : StronglyMeasurable fun p : G × G' ↦ coeff p.2 * ω p.1 p.2 * ω' p.1) :
    Integrable (fun p : G × G' ↦ coeff p.2 * ω p.1 p.2 * ω' p.1) (dg.prod dg') ∧
    (∫ g, ∫ g', coeff g' * ω g g' * ω' g ∂dg' ∂dg) =
      ∫ g', ∫ g, coeff g' * ω g g' * ω' g ∂dg ∂dg' := by
  obtain ⟨P, Q, _, _, hh⟩ := oscillator_bound (n := n) (m := m) A hA
  obtain ⟨P', Q', _, _, hh'⟩ := oscillator_bound (n := n) (m := 0) A' hA'
  have hm := (Kind.both_orders hd he hs).1
  rw [hE] at hm
  refine haar_double X Y H T T' hmeas (sq_nonneg c) (by ring) hD hd hm
    (B * P u * Q v * P' u' * Q' v') (by positivity)
    (fun g g' ↦ coeff g' * ω g g' * ω' g) hf ?_
  intro g g'
  obtain ⟨w, z, k, j, h₁, hz, heq⟩ := hω g g'
  obtain ⟨w', z', k', j', h₂, hz', heq'⟩ := hω' g
  have hi := hh (T.coord g) (T'.coord g') w h₁ z hz k j u v
  have hi' := hh' (T.coord g) (0 : Coord 0) w' h₂ z' hz' k' j' u' v'
  rw [joint_right_zero] at hi'
  rw [norm_mul, norm_mul, heq, heq']
  have hh₁ := mul_le_mul (hcoeff g') hi (norm_nonneg _) (mul_nonneg hB (X.nonneg _))
  exact (mul_le_mul hh₁ hi' (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hh₁)).trans_eq (by ring)

end BMSZ.Analysis
