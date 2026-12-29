import CombUnipotent.Howe.OrderedMatrix
import CombUnipotent.Howe.AxisEstimate

/-!
# Differentiating scalar orbit maps in the matrix coordinates

A scalar derivative for one direction suffices even with a moving
argument. Invert the group variable in the telescoping lemma, so the
factor being differentiated can be at the left of the ordered product.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact ContinuousLinearMap Filter Topology

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {d : ℝ → G} {D : E →L[ℂ] E} {n : ℕ}

omit [IsTopologicalGroup G] in
theorem Generates.commute (h : Generates π d D) (hd : Direction d)
    (x : E) (L : E →L[ℂ] ℂ) (t : ℝ) :
    L (D (π (d t) x)) = L (π (d t) (D x)) := by
  have h₁ := h (π (d t) x) L 0
  have h₂ := h x (L.comp (π (d t))) 0
  have he (s) : π (d s) (π (d t) x) = π (d t) (π (d s) x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← hd.add,
      ← hd.add, add_comm]
  simp only [hd.zero, map_one, one_apply_eq_self, he] at h₁
  simpa only [hd.zero, map_one, one_apply_eq_self, comp_apply] using h₁.unique h₂

theorem left_step (hs : ∀ x, Continuous fun g ↦ π g x)
    (h : Generates π d D) (hd : Direction d) (x : E) (L : E →L[ℂ] ℂ)
    {u : ℝ → G} {t : ℝ → ℝ} {a : ℂ} {b : ℝ}
    (hu : ContinuousAt u 0) (hz : u 0 = 1) (ha : HasDerivAt (fun s ↦ L (π (u s) x)) a 0)
    (ht : t 0 = 0) (hb : HasDerivAt t b 0) :
    HasDerivAt (fun s ↦ L (π (d (t s) * u s) x)) (a + b • L (D x)) 0 := by
  let f (g : G) := L (π g⁻¹ x)
  let g (k : G) := L (D (π k⁻¹ x))
  have h' : Direction (fun s ↦ (d s)⁻¹) :=
    ⟨hd.cont.inv, by rw [hd.zero, inv_one], fun s t ↦ by rw [add_comm, hd.add, mul_inv_rev]⟩
  have hg : Continuous g := L.continuous.comp (D.continuous.comp ((hs x).comp continuous_inv))
  have hk (k : G) (s : ℝ) :
      HasDerivAt (fun r ↦ f (k * (d r)⁻¹)) (g (k * (d s)⁻¹)) s := by
    simp only [f, g, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    rw [h.commute hd]
    exact h _ _ _
  have ha' : HasDerivAt (f ∘ (fun s ↦ (u s)⁻¹)) a 0 := by
    simpa only [Function.comp_def, f, inv_inv] using ha
  simpa only [Pi.inv_apply, f, g, hz, inv_one, map_one, one_apply_eq_self, mul_inv_rev, inv_inv]
    using Extension.line_step h' hg hk hu.inv ha' ht hb

variable [ContinuousSMul ℂ E]

def derived (D : Fin n → E →L[ℂ] E) (v : Box n) : E →L[ℂ] E :=
  ∑ j, (v j : ℂ) • D j

theorem derived_apply (D : Fin n → E →L[ℂ] E) (v : Box n) (x : E) (L : E →L[ℂ] ℂ) :
    L (derived D v x) = ∑ j, v j • L (D j x) := by
  simp [derived, sum_apply, Complex.real_smul]

omit [ContinuousSMul ℂ E] in
theorem word_derivative (hs : ∀ x, Continuous fun g ↦ π g x)
    (d : Fin n → ℝ → G) (hd : ∀ j, Direction (d j))
    (D : Fin n → E →L[ℂ] E) (h : ∀ j, Generates π (d j) (D j))
    (x : E) (L : E →L[ℂ] ℂ) (t : Fin n → ℝ → ℝ) (v : Box n)
    (ht : ∀ j, t j 0 = 0) (hv : ∀ j, HasDerivAt (t j) (v j) 0) :
    HasDerivAt (fun s ↦ L (π (MatrixBox.word d (fun j ↦ t j s)) x))
      (∑ j, v j • L (D j x)) 0 := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact hasDerivAt_const (0:ℝ) (L (π 1 x))
  | succ n ih =>
    let d' (j : Fin n) := d j.succ
    let u (s : ℝ) := MatrixBox.word d' (fun j ↦ t j.succ s)
    have hu : ContinuousAt u 0 := (MatrixBox.cont d' (fun j ↦ hd j.succ)).continuousAt.comp
      (continuousAt_pi.mpr fun j ↦ (hv j.succ).continuousAt)
    have hz : u 0 = 1 := by
      simp only [u, ht]
      exact MatrixBox.zero d' (fun j ↦ hd j.succ)
    have ha := ih d' (fun j ↦ hd j.succ) (fun j ↦ D j.succ) (fun j ↦ h j.succ)
      (fun j ↦ t j.succ) (fun j ↦ v j.succ) (fun j ↦ ht j.succ) (fun j ↦ hv j.succ)
    rw [Fin.sum_univ_succ, add_comm (v 0 • L (D 0 x))]
    exact left_step hs (h 0) (hd 0) x L hu hz ha (ht 0) (hv 0)

variable [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  (c : Coordinates G B n) {Ds : Fin n → E →L[ℂ] E}

theorem coordinate_derivative (hs : ∀ x, Continuous fun g ↦ π g x)
    (h : ∀ j, Generates π (c.d j) (Ds j)) (x : E) (L : E →L[ℂ] ℂ)
    {γ : ℝ → G} {Y : B} (hγ : ContinuousAt γ 0) (hz : γ 0 = 1)
    (hy : HasDerivAt (c.T ∘ γ) Y 0) :
    HasDerivAt (fun t ↦ L (π (γ t) x)) (L (derived Ds (c.P Y) x)) 0 := by
  obtain ⟨v, h0, _, he, hd⟩ := c.frame.inverse c.cont.continuousAt
    (MatrixBox.cont c.d (fun j ↦ c.dir (axis j))).continuousAt c.zero
  have hv : HasDerivAt (v ∘ γ) (c.P Y) 0 := hd γ Y hz hy
  rw [derived_apply]
  apply (word_derivative hs c.d (fun j ↦ c.dir (axis j)) Ds h x L
    (fun j t ↦ v (γ t) j) (c.P Y) (by simp [hz, h0])
    (fun j ↦ (proj j : Box n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hv)).congr_of_eventuallyEq
  have ht : Tendsto γ (𝓝 0) (𝓝 1) := by rw [← hz]; exact hγ
  filter_upwards [ht.eventually he] with t ht
  exact congrArg (fun g ↦ L (π g x)) ht.symm

end BMSZ.Howe.Scale
