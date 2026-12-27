import CombUnipotent.Analysis.DoubleData
import CombUnipotent.Analysis.Double

/-!
# The three scalar integrability tests for the two completed lifts

For the reverse slice it is important to have an estimate at every
parameter. An almost everywhere conclusion from Fubini would miss
the identity of a non-discrete group.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

variable {n m : ℕ} {c b ν ν' μ δ D N N' N'' : ℝ}
  {Ξ J : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}

theorem mixed_le_right (t : Coord n) (r : Coord m) :
    mixed t r ≤ n * mass r := by
  calc
    _ ≤ ∑ _i : Fin n, mass r :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = _ := by simp

set_option maxHeartbeats 600000 in
theorem joint_measurable {A : Type*} [MeasurableSpace A] (a b N N' : ℝ)
    {t : A → Coord n} {r : A → Coord m} (ht : Measurable t) (hr : Measurable r) :
    Measurable fun x ↦ exp (joint a b N N' (t x) (r x)) := by
  unfold joint mixed mass
  fun_prop

theorem single_measurable {A : Type*} [MeasurableSpace A] (a N : ℝ)
    {t : A → Coord n} (ht : Measurable t) :
    Measurable fun x ↦ exp (-a * N * mass (t x)) := by
  have h : Continuous fun p : Coord n ↦ exp (-a * N * mass p) := by
    unfold mass
    fun_prop
  exact h.measurable.comp ht

theorem haar_reverse_slice (T : Cartan dh J) (hm : Measurable T.coord)
    (Y : Density (c / 2) b ν J) (Z : HC (c / 2) b ν Ξ)
    (hc : 0 < c) (hb : 0 ≤ b) (he : 0 < N' + N'' - 2 * ν)
    (N : ℝ) (r : Coord m) :
    Integrable (fun h ↦ exp (joint (c / 2) b N N' (T.coord h) r) *
      exp (-(c / 2) * N'' * mass (T.coord h))) dh := by
  let a := c / 2
  have h₁ := joint_measurable a b N N' hm (measurable_const (a := r))
  have h₂ := single_measurable a N'' hm
  apply haar_one (M := N' + N'') T Y Z hc hb (trivial_bounded hc.le hb Z)
    (by linarith) _ (h₁.mul h₂).aestronglyMeasurable (exp_pos (-a * N * mass r + b * (n * mass r))).le
  intro h
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le), mul_one,
    ← exp_add, ← exp_add, exp_le_exp]
  unfold joint
  dsimp [a]
  linarith [mul_le_mul_of_nonneg_left (mixed_le_right (T.coord h) r) hb]

set_option maxHeartbeats 900000 in
/-- Both slices are integrable everywhere, and the product is integrable
against the product of Haar measures. -/
theorem double_bounds [SFinite dh] [SFinite dg]
    (X : Input c b ν' μ Ξ' J' W) (Y : Density (c / 2) b ν J) (Z : HC (c / 2) b ν Ξ)
    (T : Cartan dh J) (T' : Cartan dg J')
    (ht : Measurable T.coord) (ht' : Measurable T'.coord) (hw : Measurable W)
    (hb : 0 ≤ b) (hδ : b = c / 2 * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (he : 0 < N' + N'' - 2 * ν)
    (hs : δ < D + (N' + N'' - 2 * ν)) :
    DoubleBounds dh dg (W ∘ T'.coord)
      (fun z ↦ exp (joint (c / 2) b N N' (T.coord z.1) (T'.coord z.2)))
      (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h))) := by
  have hm := hw.comp ht'
  have hq := joint_measurable (c / 2) b N N'
    (ht.comp (measurable_fst (β := G))) (ht'.comp measurable_snd)
  have hr := single_measurable (c / 2) N'' ht
  refine ⟨?_, fun g ↦ haar_reverse_slice T ht Y Z X.hc hb he N (T'.coord g), ?_⟩
  · intro h
    obtain ⟨_,_,_,hi⟩ := haar_lift X Z T' hw hb hδ hD hd N'
    let f (g : G) := W (T'.coord g) * exp (joint (c / 2) b N N' (T.coord h) (T'.coord g))
    have hf : Measurable f := hm.mul
      (joint_measurable _ _ _ _ (measurable_const (a := T.coord h)) ht')
    have hn (g : G) : 0 ≤ f g := mul_nonneg (X.nonneg _) (exp_pos _).le
    have hu (g : G) : ‖(f g : ℂ)‖ = f g := by
      rw [Complex.norm_real,Real.norm_of_nonneg (hn g)]
    have H₀ := hi 1 zero_le_one (T.coord h) (fun g ↦ (f g : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable (fun g ↦ by rw [hu,one_mul,mul_comm])
    exact H₀.1.norm.congr (Filter.Eventually.of_forall hu)
  · let f (h : H) (g : G) := W (T'.coord g) *
      exp (joint (c / 2) b N N' (T.coord h) (T'.coord g)) *
      exp (-(c / 2) * N'' * mass (T.coord h))
    have hf : Measurable (Function.uncurry f) :=
      ((hm.comp measurable_snd).mul hq).mul (hr.comp measurable_fst)
    have hn (h : H) (g : G) : 0 ≤ f h g :=
      mul_nonneg (mul_nonneg (X.nonneg _) (exp_pos _).le) (exp_pos _).le
    have hu (h : H) (g : G) : ‖(f h g : ℂ)‖ = f h g := by
      rw [Complex.norm_real,Real.norm_of_nonneg (hn h g)]
    have H₀ := haar_double X Y Z T T' hw hb hδ hD hd (Kind.both_orders hd he hs).1
      1 zero_le_one (fun h g ↦ (f h g : ℂ)) (Complex.continuous_ofReal.measurable.comp hf).stronglyMeasurable
      (fun h g ↦ by rw [hu]; unfold f; exact le_of_eq (by ring))
    exact H₀.1.norm.congr (Filter.Eventually.of_forall fun z ↦ hu z.1 z.2)

end BMSZ.Analysis
