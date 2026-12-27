import CombUnipotent.Analysis.OpenCellClosureTransfer

/-! # A priori control of the small Hilbert norm from the ambient pairing -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ U] [PolynormableSpace ℂ D]
  [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
  [FirstCountableTopology U] [CompleteSpace U] [T2Space U]
  [FirstCountableTopology D] [CompleteSpace D] [T2Space D]

variable {P : Set (ℝ → K)}

private theorem cancel_square {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ c * Real.sqrt (x*y)) : x ≤ c^2 * y := by
  rcases hx.eq_or_lt with he|ht
  · rw [← he]; positivity
  apply (mul_le_mul_iff_right₀ ht).mp
  have hs := pow_le_pow_left₀ hx h 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  nlinarith

omit [IsUniformAddGroup D] [FirstCountableTopology D] [CompleteSpace D] [T2Space D] in
theorem MetricPair.match_bound
    (m : MetricPair i σ B j v) (b : QuotientDual.Paired π σ B)
    (c : QuotientDual.Paired π ρ C) (hφ : ∀ d a, C d (φ a) = B d a)
    (hA : WeakOn (σ ∘ i) P) (hU : WeakOn (ρ ∘ i) P)
    (hI : WeakOn (fun k ↦ ρ (i k)⁻¹) P)
    (hD : SmoothTopology (π ∘ i) P (normD v)) :
    ∃ q : Seminorm ℂ U, Continuous q ∧ ∀ d a, v d = j a → normA j a ≤ q (φ a) := by
  obtain ⟨r,s,hr,hs,hb⟩ := Frechet.pairing_seminorms c.continuous
  let r' := r + normD v
  have hr' : Continuous r' := hr.add v.continuous.norm
  obtain ⟨n,T,c₀,hc,hw,ht⟩ := hD.out r' hr'
  choose R S he hf using fun l ↦ (hw l).dual m b c hφ hA hU hI
  let y (l : Fin n) := s.comp ((R l).comp (S l)).toLinearMap
  let p := Finset.univ.sup y
  have hp : Continuous p := Seminorm.continuous_finsetSup fun l _ ↦
    hs.comp ((R l).continuous.comp (S l).continuous)
  let q := p.comp (((c₀^2:ℝ):ℂ) • (LinearMap.id : U →ₗ[ℂ] U))
  refine ⟨q, hp.comp (continuous_const.smul continuous_id),fun d a e ↦ ?_⟩
  have h₀ : normA j a ≤ r' d := by
    change ‖j a‖ ≤ r d + ‖v d‖
    rw [e]; exact le_add_of_nonneg_left (apply_nonneg _ _)
  change normA j a ≤ p (((c₀^2:ℝ):ℂ) • φ a)
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine h₀.trans (cancel_square (apply_nonneg _ _) (apply_nonneg _ _)
    (ht d _ (Real.sqrt_nonneg _) fun l ↦ ?_))
  obtain ⟨a',e',h'⟩ := hf l d a e
  apply (Real.le_sqrt (apply_nonneg _ _) (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))).mpr
  calc
    _ = ‖B (T l d) a'‖ := by
      change ‖v (T l d)‖ ^ 2 = _
      rw [m.value,← e', inner_self_eq_norm_sq_to_K,norm_pow]
      simp
    _ ≤ r d * s (R l (S l (φ a))) := by rw [← hφ,he,h']; exact hb _ _
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (apply_nonneg (normD v) d))
      (show y l (φ a) ≤ p (φ a) from Seminorm.le_def.mp (Finset.le_sup (Finset.mem_univ l)) _)
      (apply_nonneg _ _) (apply_nonneg r' d)

end Closure
end BMSZ.Analysis.OpenCell
