import CombUnipotent.Analysis.OpenCellCompactBox

/-! # The compact L² Sobolev estimate from one bounded coordinate box -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E Q : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {τ : ℂ →+* ℂ} {j : E →SL[τ] C(K,Q)}
  {P : Set (ℝ → K)}
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {ν : Measure K} [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]

/-- A product of one-parameter subgroups carries Lebesgue measure on
the unit cube to a measure bounded by a constant times Haar measure. -/
structure Chart (ν : Measure K) (P : Set (ℝ → K)) : Prop where
  exists_box : ∃ (ps : List (Axis P)) (C : ℝ), 0 ≤ C ∧
    ∀ f : C(K,ℝ), (∀ x, 0 ≤ f x) → box ps f 1 ≤ C * ∫ k, f k ∂ν

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem box_translate (ps : List (Axis P)) (k : K) (f g : C(K,ℝ))
    (h : ∀ x, g x = f (k*x)) (x) : box ps g x = box ps f (k*x) := by
  induction ps generalizing x with
  | nil => exact h x
  | cons p ps ih =>
    change (∫ t in (0:ℝ)..1, box ps g (x*p.val t)) =
      ∫ t in (0:ℝ)..1, box ps f (k*x*p.val t)
    simp_rw [ih,mul_assoc]

omit [ν.IsMulLeftInvariant] [IsTopologicalGroup K] [Group K] in
theorem integral_sq (ν : Measure K) [IsFiniteMeasure ν] (f : C(K,Q)) :
    (∫ k, ‖f k‖ ^ 2 ∂ν) = ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hi (v : Lp Q 2 ν) : (↑(‖v‖^2) : ℂ) = ⟪v,v⟫_ℂ := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  rw [hi,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) f] with k hk
  rw [hk,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem Chart.sup_bound (c : Chart ν P)
    (hσ : WeakOn σ P)
    (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (he : ∀ k x y, j (σ k y) x = j y (x*k)) :
    ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ), 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
      ∀ u r, 0 ≤ r → (∀ i, ‖ContinuousMap.toLp 2 ν ℂ (j (T i u))‖ ≤ r) →
      ‖j u‖ ≤ C * r := by
  obtain ⟨ps,B,hB,hb⟩ := c.exists_box
  obtain ⟨n,T,ht,h⟩ := iterate_box hσ hτ he ps
  refine ⟨n,T,Real.sqrt (3^ps.length * B),by positivity,ht,fun u r hr h₁ ↦ ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro k
  rw [← Real.sqrt_sq hr,← Real.sqrt_mul (by positivity),mul_assoc]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  apply h (ContinuousMap.evalCLM ℝ k).toLinearMap (fun _ _ h ↦ h k)
  intro i
  let f := mass j (T i u)
  let g : C(K,ℝ) := ⟨fun x ↦ f (k*x),f.continuous.comp (continuous_const.mul continuous_id)⟩
  have heq := box_translate ps k f g (fun _ ↦ rfl) 1
  rw [mul_one] at heq
  change box ps f k ≤ B * r ^ 2
  rw [← heq]
  apply (hb g (fun _ ↦ sq_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ hB
  change (∫ x, f (k*x) ∂ν) ≤ _
  rw [integral_mul_left_eq_self]
  change (∫ x, ‖j (T i u) x‖ ^ 2 ∂ν) ≤ _
  rw [integral_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h₁ i) _

end Compact
end BMSZ.Analysis.OpenCell
