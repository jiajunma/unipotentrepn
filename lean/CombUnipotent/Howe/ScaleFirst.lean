import CombUnipotent.Howe.ScaleLimit

/-!
# The first derivative limit in a fixed seminorm

Choose a norming functional separately at every index of the error.
The linear limit for this varying scalar sequence cancels the principal
derivative in every direction. Conjugation then gives the same formula
in each fixed translate of the original seminorm.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open MeasureTheory Filter Topology Analysis.OpenCell.Frechet
open scoped SchwartzMap LineDeriv

variable {n : ℕ}

/-- The constant coefficient direction in the chosen basis. -/
def direction (w : Box n) (φ : 𝓢(Box n, ℂ)) : 𝓢(Box n, ℂ) :=
  ∑ j, (w j : ℂ) • ∂_{axis j} φ

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  (c : Coordinates G B n)
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))
  (q : Controlled π) {r : ℕ → ℝ} {v : ℕ → E}

include hd in
theorem scaled_first (hr : Tendsto r along (𝓝 0)) (hn : ∀ i, 0 < r i)
    (hv : ∀ i, q.p (v i) = 1) (w : Box n) (φ : 𝓢(Box n, ℂ)) :
    Tendsto (fun i ↦ q.p ((r i : ℂ) • derived D w ((Window.unit c).smear hs (r i) φ (v i)) +
      (Window.unit c).smear hs (r i) (direction w φ) (v i))) along (𝓝 0) := by
  let s (i : ℕ) (ψ : 𝓢(Box n, ℂ)) := (Window.unit c).smear hs (r i) ψ (v i)
  let z (i : ℕ) := (r i : ℂ) • derived D w (s i φ) + s i (direction w φ)
  choose L hL hl using fun i ↦ norming q.cont (z i)
  obtain ⟨M, hM⟩ := scalar_limit c hs q r hv L hL
  have hx (j : Fin n) : Tendsto (fun i ↦ (r i:ℂ) * L i (D j (s i φ))) along
      (𝓝 (-M (∂_{axis j} φ))) := by
    simpa [s, product, jets, Window.unit_zero] using
      scaled_word hs q hd hr (.of_forall fun i ↦ (hn i).ne') hv hL hM (Window.unit c) φ [j]
  have hy : Tendsto (fun i ↦ L i (z i)) along (𝓝 0) := by
    have hu := (tendsto_finsetSum Finset.univ fun j _ ↦
      (hx j).const_mul (w j : ℂ)).add (hM (direction w φ))
    simp only [direction, map_sum, map_smul, smul_eq_mul, mul_neg, Finset.sum_neg_distrib,
      neg_add_cancel] at hu
    refine hu.congr fun i ↦ ?_
    simp only [z, map_add, map_smul, smul_eq_mul, derived_apply, Complex.real_smul,
      Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  simpa only [norm_zero, hl] using hy.norm

omit [IsTopologicalGroup G] [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E] in
theorem seminorm_transfer {x y : ℕ → E} {a : ℝ} (q : Controlled π)
    (he : Tendsto (fun i ↦ q.p (x i + y i)) along (𝓝 0))
    (hy : Tendsto (fun i ↦ q.p (y i)) along (𝓝 a)) :
    Tendsto (fun i ↦ q.p (x i)) along (𝓝 a) := by
  have hl := hy.sub he
  have hu := he.add hy
  rw [sub_zero] at hl
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i ↦ ?_) (fun i ↦ ?_)
  · exact sub_le_iff_le_add.mpr (by
      simpa only [add_sub_cancel_left, add_comm] using sub_le q.p (x i + y i) (x i))
  simpa only [add_sub_cancel_right] using sub_le q.p (x i + y i) (y i)

include hd in
theorem translated_first [SeparatingDual ℂ E] (hr : Tendsto r along (𝓝 0))
    (hn : ∀ i, 0 < r i) (hv : ∀ i, q.p (v i) = 1) (g : G) (j : Fin n)
    (φ : 𝓢(Box n, ℂ)) {a : ℝ}
    (hy : Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i)
      (direction (c.adjoint g (axis j)) φ) (v i)))) along (𝓝 a)) :
    Tendsto (fun i ↦ r i * q.p (D j (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))))
      along (𝓝 a) := by
  let s (i : ℕ) (ψ : 𝓢(Box n, ℂ)) := (Window.unit c).smear hs (r i) ψ (v i)
  let w := c.adjoint g (axis j)
  have hcov (x) : π g⁻¹ (derived D w x) = D j (π g⁻¹ x) := by
    have h := c.covariance hs hd g (axis j) (π g⁻¹ x)
    have eh : π g (π g⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [derived_axis, eh] at h
    unfold w
    rw [← h, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  let x (i : ℕ) := (r i : ℂ) • D j (π g⁻¹ (s i φ))
  suffices Tendsto (fun i ↦ q.p (x i)) along (𝓝 a) by
    simpa only [x, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hn _).le] using this
  apply seminorm_transfer q _ hy
  have hu := (scaled_first c hs hd q hr hn hv w φ).const_mul (q.cost g⁻¹)
  rw [mul_zero] at hu
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun i ↦ ?_) hu
  have hb := q.bound g⁻¹ ((r i : ℂ) • derived D w (s i φ) + s i (direction w φ))
  rw [map_add, map_smul, hcov] at hb
  exact hb

end BMSZ.Howe.Scale
