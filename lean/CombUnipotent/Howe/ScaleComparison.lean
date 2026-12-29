import CombUnipotent.Howe.ScaleFunctional

/-! # Passing the comparison at half scale to each translated limit -/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology
open scoped SchwartzMap

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {n : ℕ} {D : Fin n → E →L[ℂ] E} {T : E →L[ℂ] F}
  {p : Controlled σ} {q : Controlled π}
  (a : Failure T p q D)

theorem Failure.compare (i : ℕ) (y : E) :
    q.p y ≤ a.C i * p.p (T y) + 2 * ∑ j, a.r i * q.p (D j y) := by
  have hp := a.pos i
  have hn (j) : 0 ≤ a.r i * q.p (D j y) := mul_nonneg hp.le (apply_nonneg _ _)
  by_cases h : ∀ j, q.p (D j y) ≤ ((a.r i)⁻¹/2) * q.p y
  · exact le_add_of_le_of_nonneg (a.half i y h)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ ↦ hn j)))
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine le_add_of_nonneg_of_le (mul_nonneg (a.cost i).le (apply_nonneg _ _))
    (le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ ↦ hn k)
      (Finset.mem_univ j)) (by norm_num : (0:ℝ) ≤ 2)))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0:ℝ) < 2), inv_mul_lt_iff₀ hp] at hj
  exact hj.le.trans_eq (by ring)

variable [IsTopologicalGroup G]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  (c : Coordinates G B n)
  (hs : ∀ x, Continuous fun g ↦ π g x) (ht : ∀ y, Continuous fun g ↦ σ g y)
  (he : ∀ g x, T (π g x) = σ g (T x)) (hd : ∀ j, Generates π (c.d j) (D j))

include he ht in
omit [T2Space E] in
theorem Failure.negligible (g : G) (φ : 𝓢(Box n, ℂ)) :
    Tendsto (fun i ↦ a.C i * p.p (T (π g⁻¹
      ((Window.unit c).smear hs (a.r i) φ (a.v i))))) along (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := (Window.unit c).bounded ht p φ
  have hm := (a.small.mono_left Nat.hyperfilter_le_atTop).const_mul (p.cost g⁻¹*K)
  rw [mul_zero] at hm
  refine squeeze_zero (fun i ↦ mul_nonneg (a.cost i).le (apply_nonneg _ _)) (fun i ↦ ?_) hm
  rw [he, (Window.unit c).natural hs ht T he]
  exact (mul_le_mul_of_nonneg_left ((p.bound _ _).trans
    (mul_le_mul_of_nonneg_left (hK _ _) (p.pos _).le)) (a.cost i).le).trans_eq (by ring)

include he ht hd in
theorem Failure.inequality [SeparatingDual ℂ E] {l : G → 𝓢(Box n, ℂ) → ℝ}
    (hl : ∀ g φ, Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (a.r i) φ (a.v i))))
      along (𝓝 (l g φ))) (g : G) (φ : 𝓢(Box n, ℂ)) :
    l g φ ≤ 2 * ∑ j, l g (direction (c.adjoint g (axis j)) φ) := by
  have hr := (a.tends.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds
  have hD (j : Fin n) := translated_first c hs hd q hr a.pos a.norm g j φ
    (hl g (direction (c.adjoint g (axis j)) φ))
  have hm := (a.negligible c hs ht he g φ).add ((tendsto_finsetSum Finset.univ
    (fun j _ ↦ hD j)).const_mul 2)
  rw [zero_add] at hm
  exact le_of_tendsto_of_tendsto' (hl g φ) hm (fun i ↦ a.compare i _)

end BMSZ.Howe.Scale
