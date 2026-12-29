import CombUnipotent.Theory.JAMSFiniteTranslate
import CombUnipotent.Theory.JAMSCompactCoefficient

/-! # A nonzero Hilbert map obtained by restricting a coefficient to the circle -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open MeasureTheory CompactRow
open scoped Real

variable {P : ℝ} [Fact (0 < P)]

theorem circle_square (f : C(AddCircle P, ℂ)) :
    ‖ContinuousMap.toLp 2 (volume : Measure (AddCircle P)) ℂ f‖ ^ 2 =
      ∫ t in (0 : ℝ)..P, ‖f (t : AddCircle P)‖ ^ 2 := by
  rw [← circle_integral P (fun t ↦ ‖f t‖ ^ 2)]
  apply Complex.ofReal_injective
  have hi {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
      ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K x).symm
  rw [hi, compact_l2_pair, ← integral_complex_ofReal]
  simp only [hi]

variable {G : Type} [Group G] (X : Action G) (L : X.V →L[ℂ] ℂ) (i : AddCircle P → G)

def periodCoefficient (hj : Continuous fun p : X.V × AddCircle P ↦ X.act (i p.2) p.1) :
    X.V →L[ℂ] C(AddCircle P, ℂ) where
  toFun v := ⟨fun t ↦ L (X.act (i t) v),
    L.continuous.comp (hj.comp (continuous_const.prodMk continuous_id))⟩
  map_add' v w := ContinuousMap.ext fun t ↦ by
    change L (X.act (i t) (v + w)) = L (X.act (i t) v) + L (X.act (i t) w)
    rw [map_add, map_add]
  map_smul' c v := ContinuousMap.ext fun t ↦ by
    change L (X.act (i t) (c • v)) = c • L (X.act (i t) v)
    rw [map_smul, map_smul]
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (L.continuous.comp hj)

theorem coefficient_hilbert (k : ℝ → G) (h0 : k 0 = 1)
    (hi : ∀ t : ℝ, i (t : AddCircle P) = k t)
    (hj : Continuous fun p : X.V × AddCircle P ↦ X.act (i p.2) p.1)
    (hne : ∃ v, L v ≠ 0) :
    ∃ T : X.V →L[ℂ] Lp ℂ 2 (volume : Measure (AddCircle P)),
      (∃ v, T v ≠ 0) ∧ ∀ v, ‖T v‖ ^ 2 =
        ∫ t in (0 : ℝ)..P, ‖L (X.act (k t) v)‖ ^ 2 := by
  let A := periodCoefficient X L i hj
  let μ : Measure (AddCircle P) := volume
  refine ⟨(ContinuousMap.toLp 2 μ ℂ).comp A, ?_, fun v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hne
    refine ⟨v, compact_l2_detect μ (A v) ((0 : ℝ) : AddCircle P) ?_⟩
    change L (X.act (i ((0 : ℝ) : AddCircle P)) v) ≠ 0
    rw [hi, h0, map_one]
    exact hv
  · rw [ContinuousLinearMap.comp_apply, circle_square]
    change (∫ t in (0 : ℝ)..P, ‖L (X.act (i (t : AddCircle P)) v)‖ ^ 2) = _
    simp only [hi]

theorem rotation_preserves {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : X.V →L[ℂ] E) (k : ℝ → G)
    (ha : ∀ t s, k (t + s) = k t * k s) (hp : Function.Periodic k (2 * π))
    (ht : ∀ v, ‖T v‖ ^ 2 = ∫ t in (0 : ℝ)..2 * π, ‖L (X.act (k t) v)‖ ^ 2)
    (s : ℝ) : k s ∈ preservesNorm X T := by
  intro v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ht, ht]
  have hf : Function.Periodic (fun t ↦ ‖L (X.act (k t) v)‖ ^ 2) (2 * π) := by
    intro t
    simp only [hp t]
  convert rotation_integral _ _ hf s using 1
  simp only [ha, map_mul, Module.End.mul_apply]

end BMSZ.Theory.Paper.JAMS.RankTwo
