import CombUnipotent.Analysis.TensorPair
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration of a family of bilinear forms

Measurability on dense subspaces suffices. For each pair we approximate in
the two controlling seminorms. Neither ambient topology has to be metrizable.
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace MeasureTheory Filter Topology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {G : Type*} [MeasurableSpace G] {dg : Measure G} {M : G → ℝ}

/-- Integrate both slots with a single choice of measure. -/
def integratePair (B : G → Pairing E F)
    (hi : ∀ x y, Integrable (fun g ↦ B g x y) dg) : Pairing E F :=
  LinearMap.mk₂ ℂ (fun x y ↦ ∫ g, B g x y ∂dg)
    (fun x x' y ↦ by
      simp only [map_add, LinearMap.add_apply]
      exact integral_add (hi x y) (hi x' y))
    (fun c x y ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      exact integral_smul _ _)
    (fun x y y' ↦ by
      simp only [map_add]
      exact integral_add (hi x y) (hi x y'))
    (fun c x y ↦ by
      simp only [map_smul]
      exact integral_smul _ _)

@[simp] theorem integratePair_apply (B : G → Pairing E F)
    (hi : ∀ x y, Integrable (fun g ↦ B g x y) dg) (x y) :
    integratePair B hi x y = ∫ g, B g x y ∂dg := rfl

variable [TopologicalSpace E] [TopologicalSpace F]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  {p : Seminorm ℂ E} {q : Seminorm ℂ F}

/-- A seminorm estimate promotes measurability on a dense product to
measurability at every vector pair. The approximants do not depend on g. -/
theorem pairing_measurable {I K : Type*} {i : I → E} {j : K → F}
    (di : DenseRange i) (dj : DenseRange j) (hp : Continuous p) (hq : Continuous q)
    (B : G → Pairing E F) (hM : ∀ g, 0 ≤ M g)
    (h : ∀ g x y, ‖B g x y‖ ≤ M g * p x * q y)
    (hm : ∀ a b, AEStronglyMeasurable (fun g ↦ B g (i a) (j b)) dg)
    (x y) : AEStronglyMeasurable (fun g ↦ B g x y) dg := by
  let u := fun z : E × F ↦ p (z.1 - x) * q z.2 + p x * q (z.2 - y)
  have cu : Continuous u :=
    ((hp.comp (continuous_fst.sub continuous_const)).mul (hq.comp continuous_snd)).add
      (continuous_const.mul (hq.comp (continuous_snd.sub continuous_const)))
  have approx (n : ℕ) : ∃ z : I × K, u (Prod.map i j z) < 1 / ((n : ℝ) + 1) := by
    refine (di.prodMap dj).exists_mem_open (isOpen_lt cu
      (continuous_const (y := 1 / ((n : ℝ) + 1))))
      ⟨(x, y), ?_⟩
    change u (x, y) < _
    simp only [u, sub_self, map_zero, zero_mul, mul_zero, add_zero]
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (one_pos : (0:ℝ) < 1))
  choose a ha using approx
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n g ↦ B g (i (a n).1) (j (a n).2))
    (fun n ↦ hm _ _) (Eventually.of_forall ?_)
  intro g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M g)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht
  let v := i (a n).1
  let w := j (a n).2
  have he : B g v w - B g x y = B g (v - x) w + B g x (w - y) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  change ‖B g v w - B g x y‖ ≤ _
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add (h _ _ _) (h _ _ _))).trans ?_
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (ha n).le (hM g)

/-- Absolute convergence and joint continuity with the original seminorms. -/
theorem integrate_dominated (B : G → Pairing E F)
    (hp : Continuous p) (hq : Continuous q) (hM : Integrable M dg)
    (h : ∀ g x y, ‖B g x y‖ ≤ M g * p x * q y)
    (hm : ∀ x y, AEStronglyMeasurable (fun g ↦ B g x y) dg) :
    ∃ A : Pairing E F, (Continuous fun z : E × F ↦ A z.1 z.2) ∧
      ∀ x y, Integrable (fun g ↦ B g x y) dg ∧
        (∫ g, ‖B g x y‖ ∂dg) ≤ (∫ g, M g ∂dg) * p x * q y ∧
        A x y = ∫ g, B g x y ∂dg := by
  have hi (x y) := ((hM.mul_const (p x)).mul_const (q y)).mono' (hm x y)
    (Eventually.of_forall fun g ↦ h g x y)
  have hb (x y) : (∫ g, ‖B g x y‖ ∂dg) ≤ (∫ g, M g ∂dg) * p x * q y := by
    simpa only [integral_mul_const] using integral_mono (hi x y).norm
      ((hM.mul_const (p x)).mul_const (q y)) (fun g ↦ h g x y)
  exact ⟨integratePair B hi, pairing_continuous _ hp hq (C := ∫ g, M g ∂dg)
    (fun x y ↦ (norm_integral_le_integral_norm _).trans (hb x y)),
    fun x y ↦ ⟨hi x y, hb x y, rfl⟩⟩

end BMSZ.Analysis
