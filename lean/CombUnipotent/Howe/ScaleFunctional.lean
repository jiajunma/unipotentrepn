import CombUnipotent.Howe.ScaleFirst

/-!
# A nonzero limiting functional and its control by all translates

The first derivative bound on the bad sequence leaves a uniform
positive lower bound on a single sufficiently small mass-one test.
Translated bounds by the Schwartz L¹ seminorm yield continuity and
transfer vanishing back to the original functional.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open MeasureTheory Filter Topology Analysis.OpenCell.Frechet
open scoped SchwartzMap NNReal

variable {n : ℕ}

theorem absolute_control (C : ℝ) (hc : 0 ≤ C) :
    ∃ u : Seminorm ℂ 𝓢(Box n, ℂ), Continuous u ∧ ∀ φ, u φ = C * ∫ x, ‖φ x‖ := by
  let T := SchwartzMap.toLpCLM ℂ ℂ 1 (volume (α := Box n))
  let p : Seminorm ℂ 𝓢(Box n, ℂ) := (normSeminorm ℂ _).comp T.toLinearMap
  let b : ℝ≥0 := ⟨C,hc⟩
  refine ⟨b • p, continuous_const.mul T.continuous.norm, fun φ ↦ ?_⟩
  change C * ‖φ.toLp 1 volume‖ = _
  rw [SchwartzMap.norm_toLp_one]

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  {hs : ∀ x, Continuous fun g ↦ π g x}
  {q : Controlled π} {r : ℕ → ℝ} {v : ℕ → E}
  {L : ℕ → E →L[ℂ] ℂ} {M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ}
  {l : G → 𝓢(Box n, ℂ) → ℝ}

theorem limit_bound (hv : ∀ i, q.p (v i) = 1)
    (hl : ∀ g φ, Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))) along
      (𝓝 (l g φ))) (g : G) :
    ∃ u : Seminorm ℂ 𝓢(Box n, ℂ), Continuous u ∧ ∀ φ, l g φ ≤ u φ := by
  obtain ⟨C, hc, hC⟩ := (Window.unit c).cost_bound q
  obtain ⟨u,hu,he⟩ := absolute_control (n := n) (q.cost g⁻¹ * C) (mul_nonneg (q.pos _).le hc)
  refine ⟨u,hu,fun φ ↦ le_of_tendsto (hl g φ) (.of_forall fun i ↦ ?_)⟩
  apply (q.bound _ _).trans
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (q.pos _).le
  simpa only [hv i, mul_one] using (Window.unit c).smear_bound hs q hC (r i) φ (v i)

theorem dominated (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
    (hM : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) along (𝓝 (M φ)))
    (hl : ∀ g φ, Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))) along
      (𝓝 (l g φ))) (g : G) (φ) : ‖M φ‖ ≤ q.cost g * l g φ := by
  refine le_of_tendsto_of_tendsto' (hM φ).norm ((hl g φ).const_mul (q.cost g)) fun i ↦ ?_
  have h := q.bound g (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact (hL i _).trans h

theorem limit_nonzero (hd : ∀ j, Generates π (c.d j) (D j))
    (hr : Tendsto r along (𝓝[>] 0)) (hn : ∀ i, 0 < r i)
    (hv : ∀ i j, q.p (D j (v i)) ≤ (r i)⁻¹)
    (hL : ∀ i x, ‖L i x‖ ≤ q.p x) (h₁ : ∀ i, ‖L i (v i)‖ = 1)
    (hM : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) along (𝓝 (M φ))) :
    ∃ φ, M φ ≠ 0 := by
  obtain ⟨C,hc,hC⟩ := first_error c hs hd q
  let b := (1/2)/C
  have hb : 0 < b := by unfold b; positivity
  let φ := profile n b hb
  suffices (1:ℝ)/2 ≤ ‖M φ.f‖ from ⟨φ.f, norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) this)⟩
  apply ge_of_tendsto (hM φ.f).norm
  filter_upwards [hr.eventually (hC b hb)] with i hi
  let y := (Window.unit c).smear hs (r i) φ.f (v i)
  have h : ‖L i (v i) - L i y‖ ≤ (1:ℝ)/2 := by
    rw [← map_sub]
    apply ((hL i _).trans (hi φ (v i) _ (inv_pos.mpr (hn i)).le (hv i))).trans_eq
    unfold b
    have := hn i
    field_simp
  have ht := norm_sub_norm_le (L i (v i)) (L i y)
  change (1:ℝ)/2 ≤ ‖L i y‖
  linarith only [h, h₁ i, ht]

end BMSZ.Howe.Scale
