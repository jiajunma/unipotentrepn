import CombUnipotent.Analysis.SphericalVectorPicture

/-!
# Hilbert completion and the spherical line of normalized induction

The compact formula extends from C(K) to L²(K). Only the scalar change
of variables in the compact picture is used for unitarity.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Iwasawa
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk]

abbrev Space (dk : Measure K) := Lp ℂ 2 dk

abbrev embed : C(K, ℂ) →L[ℂ] Space dk := ContinuousMap.toLp 2 dk ℂ

theorem inner_embed (u v : C(K, ℂ)) :
    ⟪embed dk u, embed dk v⟫_ℂ = ∫ k, ⟪u k, v k⟫_ℂ ∂dk := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk u, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk v]
    with k h₁ h₂
  exact congrArg₂ (inner ℂ) h₁ h₂

theorem norm_embed (u : C(K, ℂ)) : ‖embed dk u‖^2 = ∫ k, ‖u k‖^2 ∂dk := by
  apply Complex.ofReal_injective
  have h := inner_embed dk u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow]
  exact h

theorem unit : ‖embed dk 1‖ = 1 := by
  have h := norm_embed dk 1
  simp only [one_apply, norm_one, one_pow, integral_const, probReal_univ, one_smul] at h
  nlinarith [norm_nonneg (embed dk 1)]

theorem linear_form (u : C(K, ℂ)) : ⟪embed dk 1, embed dk u⟫_ℂ = ∫ k, u k ∂dk := by
  simp [inner_embed]

variable [T2Space G] [dk.WeaklyRegular]

theorem dense : DenseRange (embed dk) :=
  ContinuousMap.toLp_denseRange ℂ dk ℂ (by simp)

variable {dk} [IsTopologicalGroup G] (A : Iwasawa dk)

def op (g : G) : Space dk ≃ₗᵢ[ℂ] Space dk :=
  (A.action g).extendOfIsometry (embed dk).toLinearMap (embed dk).toLinearMap
    (dense dk) (dense dk) fun u ↦ by
      change ‖embed dk (A.act g u)‖ = ‖embed dk u‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_embed, norm_embed, A.energy]

theorem op_embed (g : G) (u : C(K, ℂ)) :
    A.op g (embed dk u) = embed dk (A.act g u) := by
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

def representation : Action G (Space dk) where
  toFun := A.op
  map_one' := by
    ext1 z
    change A.op 1 z = z
    refine (dense dk).induction ?_ (isClosed_eq (A.op 1).continuous continuous_id) z
    rintro _ ⟨u, rfl⟩
    rw [op_embed, act_one]
  map_mul' g h := by
    ext1 z
    change A.op (g*h) z = A.op g (A.op h z)
    refine (dense dk).induction ?_ (isClosed_eq (A.op (g*h)).continuous
      ((A.op g).continuous.comp (A.op h).continuous)) z
    rintro _ ⟨u, rfl⟩
    rw [op_embed, op_embed, op_embed, act_mul]

theorem representation_embed (g : G) (u : C(K, ℂ)) :
    A.representation g (embed dk u) = embed dk (A.act g u) := A.op_embed g u

theorem strong (z : Space dk) : Continuous (fun g ↦ A.representation g z) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨u, hu⟩ := (dense dk).exists_dist_lt z (show 0 < ε/3 by linarith)
  have h : Continuous (fun g ↦ A.representation g (embed dk u)) := by
    simp_rw [A.representation_embed]
    exact (embed dk).continuous.comp (A.act_cont u)
  have hv := Metric.tendsto_nhds.mp (h.tendsto t) (ε/3) (by linarith)
  filter_upwards [hv] with s hs
  refine (dist_triangle4 _ (A.representation s (embed dk u))
    (A.representation t (embed dk u)) _).trans_lt ?_
  rw [(A.representation s).isometry.dist_eq, (A.representation t).isometry.dist_eq,
    dist_comm (embed dk u)]
  linarith

theorem fixed (k : K) : A.representation k (embed dk 1) = embed dk 1 := by
  rw [A.representation_embed]
  congr 1
  ext t
  rw [A.act_K]
  rfl

theorem value (g : G) :
    ⟪embed dk 1, A.representation g (embed dk 1)⟫_ℂ = (A.xi g : ℂ) := by
  simp only [A.representation_embed, linear_form, act_apply, one_apply,
    mul_one, integral_complex_ofReal, xi]

variable [dk.IsMulLeftInvariant]

/-- The K-average of an embedded continuous function is its scalar mean. -/
theorem projection (u : C(K, ℂ)) :
    (∫ t : K, A.representation t (embed dk u) ∂dk) = (∫ k, u k ∂dk) • embed dk 1 := by
  have hi : Integrable (fun t : K ↦ A.act t u) dk :=
    ((A.act_cont u).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [A.representation_embed]
  rw [(embed dk).integral_comp_comm hi, A.average, map_smul]

/-- A fixed vector is a scalar multiple of the constant function, also
in the Hilbert completion. -/
theorem line (y : Space dk) (hy : ∀ k : K, A.representation k y = y) :
    ∃ c : ℂ, y = c • embed dk 1 := by
  refine ⟨conj (⟪y, embed dk 1⟫_ℂ), ?_⟩
  apply ext_inner_right ℂ
  intro z
  refine (dense dk).induction ?_ (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) z
  rintro _ ⟨u, rfl⟩
  have hi : Integrable (fun t : K ↦ A.representation t (embed dk u)) dk :=
    ((A.strong _).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht (k : K) :
      innerSL ℂ y (A.representation k (embed dk u)) = ⟪y, embed dk u⟫_ℂ := by
    simpa only [innerSL_apply_apply, hy] using
      (A.representation (k : G)).inner_map_map y (embed dk u)
  have h := congrArg (innerSL ℂ y) (A.projection u)
  rw [← (innerSL ℂ y).integral_comp_comm hi] at h
  simp only [ht, integral_const, probReal_univ, one_smul, innerSL_apply_apply,
    inner_smul_right] at h
  rw [inner_smul_left, starRingEnd_apply, starRingEnd_apply, star_star,
    linear_form, mul_comm]
  exact h

theorem spherical [dk.IsOpenPosMeasure] :
    SphericalVector K A.representation (embed dk 1) A.xi :=
  ⟨A.strong, unit dk, A.fixed, A.line, A.value, A.xi_pos⟩

theorem formula [dk.IsOpenPosMeasure] : XiFormula dk A.xi := A.spherical.formula dk

end BMSZ.Analysis.Positive.Iwasawa
