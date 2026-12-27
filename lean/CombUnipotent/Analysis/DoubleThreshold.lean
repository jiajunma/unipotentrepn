import CombUnipotent.Analysis.RankOne
import Mathlib.MeasureTheory.Group.Prod

/-!
# Sharp two-variable test for the scalar kernel in Proposition 7.4

The two closed triangular regions of a quadrant are shears of product sets.
No conclusion about necessity for arbitrary matrix coefficients is used here.
-/

noncomputable section
namespace BMSZ.Analysis.DoubleThreshold
open Real MeasureTheory Set Filter

variable {a D E δ R : ℝ}

/-- The variables are (t,r) in that order. -/
def kernel (a D E δ : ℝ) (x : ℝ × ℝ) :=
  exp (-a * D * x.2 - a * E * x.1 + a * δ * min x.1 x.2)

def quadrant (R : ℝ) := Ici R ×ˢ Ici R

def upper (R : ℝ) := {x : ℝ × ℝ | R ≤ x.1 ∧ x.1 ≤ x.2}

theorem ray (hR : 0 ≤ R) (b : ℝ) :
    IntegrableOn (fun x ↦ exp (-b * x)) (Ici R) ↔ 0 < b := by
  constructor
  · intro h
    by_contra hn
    have hc : IntegrableOn (fun _ ↦ (1 : ℝ)) (Ici R) := by
      apply Integrable.mono' h aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [norm_one,Real.one_le_exp_iff]
      exact mul_nonneg (neg_nonneg.mpr (not_lt.mp hn)) (hR.trans hx)
    simpa using (integrableOn_const_iff (C := (1 : ℝ))).mp hc
  · exact fun hb ↦ (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) R)

/-- Both directions of product separation for exponential rays. -/
theorem rectangle (hR : 0 ≤ R) (b c : ℝ) :
    IntegrableOn (fun x : ℝ × ℝ ↦ exp (-b * x.1) * exp (-c * x.2)) (Ici R ×ˢ Ici 0) ↔
      0 < b ∧ 0 < c := by
  rw [← ray hR b,← ray (R := 0) le_rfl c]
  unfold IntegrableOn
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  constructor
  · intro h
    have h₀ : (ae ((volume : Measure ℝ).restrict (Ici 0))).NeBot :=
      ae_restrict_neBot.mpr (by simp)
    have h₁ : (ae ((volume : Measure ℝ).restrict (Ici R))).NeBot :=
      ae_restrict_neBot.mpr (by simp)
    obtain ⟨x,hx⟩ := h.prod_right_ae.exists
    obtain ⟨y,hy⟩ := h.prod_left_ae.exists
    exact ⟨(integrable_mul_const_iff (exp_pos (-c * y)).ne'.isUnit _).mp hy,
      (integrable_const_mul_iff (exp_pos (-b * x)).ne'.isUnit _).mp hx⟩
  · exact fun h ↦ h.1.mul_prod h.2

theorem shear_preimage (R : ℝ) :
    (fun x : ℝ × ℝ ↦ (x.1,x.1+x.2)) ⁻¹' upper R = Ici R ×ˢ Ici 0 := by
  ext x
  simp [upper]
  rfl

theorem shear_on (a D E δ R : ℝ) :
    EqOn (kernel a D E δ ∘ (fun x : ℝ × ℝ ↦ (x.1,x.1+x.2)))
      (fun x ↦ exp (-(a * (D + E - δ)) * x.1) * exp (-(a * D) * x.2)) (Ici R ×ˢ Ici 0) := by
  intro x hx
  have hx' : 0 ≤ x.2 := hx.2
  dsimp only [Function.comp_apply,kernel]
  rw [min_eq_left (by linarith : x.1 ≤ x.1+x.2),← Real.exp_add]
  congr 1
  ring

/-- On the upper triangle, shear by r=t+y. The two margins become D and D+E-δ. -/
theorem upper_iff (ha : 0 < a) (hR : 0 ≤ R) :
    IntegrableOn (kernel a D E δ) (upper R) ↔ 0 < D ∧ δ < D + E := by
  have hp := measurePreserving_prod_add (volume : Measure ℝ) volume
  rw [Measure.volume_eq_prod,← hp.integrableOn_comp_preimage
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding,
    shear_preimage,integrableOn_congr_fun (shear_on a D E δ R)
      (measurableSet_Ici.prod measurableSet_Ici)]
  rw [← Measure.volume_eq_prod,rectangle hR,mul_pos_iff_of_pos_left ha,
    mul_pos_iff_of_pos_left ha,sub_pos,and_comm]

theorem quadrant_eq (R : ℝ) : quadrant R = upper R ∪ Prod.swap ⁻¹' upper R := by
  ext x
  simp only [quadrant,Set.mem_prod,Set.mem_Ici,upper,Set.mem_union,Set.mem_preimage,
    Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap]
  grind

theorem swap (a D E δ : ℝ) : kernel a D E δ ∘ Prod.swap = kernel a E D δ := by
  funext x
  simp only [kernel,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,min_comm x.2 x.1]
  congr 1
  ring

/-- Exact simultaneous convergence criterion for any nonnegative cutoff.
No sign assumption on δ is needed. Equality at any margin forces divergence. -/
theorem integrable_iff (ha : 0 < a) (hR : 0 ≤ R) :
    IntegrableOn (kernel a D E δ) (quadrant R) ↔ 0 < D ∧ 0 < E ∧ δ < D + E := by
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  rw [quadrant_eq,integrableOn_union,upper_iff ha hR,
    ← hs.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding]
  have h : Prod.swap ⁻¹' (Prod.swap ⁻¹' upper R) = upper R := by ext; simp
  rw [h,swap,upper_iff ha hR,add_comm E D]
  tauto

theorem measurable_quadrant (R : ℝ) : MeasurableSet (quadrant R) :=
  measurableSet_Ici.prod measurableSet_Ici

theorem continuous (a D E δ : ℝ) : Continuous (kernel a D E δ) := by
  unfold kernel
  fun_prop

theorem positive (a D E δ : ℝ) (x : ℝ × ℝ) : 0 < kernel a D E δ x := exp_pos _

variable {V : Type*} [NormedAddCommGroup V] {f : ℝ × ℝ → V}

/-- A lower bound only on a tail quadrant suffices for necessity.
This permits Jacobians that vanish at a chamber wall. -/
theorem necessary (ha : 0 < a) (hR : 0 ≤ R)
    (hf : IntegrableOn f (quadrant 0)) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ quadrant R, c * kernel a D E δ x ≤ ‖f x‖) :
    0 < D ∧ 0 < E ∧ δ < D + E := by
  have hi : IntegrableOn f (quadrant R) :=
    hf.mono_set (fun _ hx ↦ ⟨hR.trans hx.1,hR.trans hx.2⟩)
  apply (integrable_iff ha hR).mp
  apply (integrable_const_mul_iff hc.ne'.isUnit _).mp
  apply (Integrable.norm hi).mono' (continuous_const.mul (continuous a D E δ)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurable_quadrant R)] with x hx
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_pos hc (positive _ _ _ _ _)).le]
  exact hl x hx

theorem sufficient (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (quadrant 0)))
    {C : ℝ} (hu : ∀ x ∈ quadrant 0, ‖f x‖ ≤ C * kernel a D E δ x)
    (h : 0 < D ∧ 0 < E ∧ δ < D + E) : IntegrableOn f (quadrant 0) := by
  have hk := (integrable_iff ha (R := 0) le_rfl).mpr h
  apply Integrable.mono' (Integrable.const_mul hk C) hm
  filter_upwards [ae_restrict_mem (measurable_quadrant 0)] with x hx
  exact hu x hx

/-- Sharp criterion for norm-comparable scalar or vector-valued kernels. -/
theorem comparison_iff (ha : 0 < a) (hR : 0 ≤ R)
    (hm : AEStronglyMeasurable f (volume.restrict (quadrant 0)))
    {c C : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ quadrant R, c * kernel a D E δ x ≤ ‖f x‖)
    (hu : ∀ x ∈ quadrant 0, ‖f x‖ ≤ C * kernel a D E δ x) :
    IntegrableOn f (quadrant 0) ↔ 0 < D ∧ 0 < E ∧ δ < D + E :=
  ⟨fun hf ↦ necessary ha hR hf hc hl,sufficient ha hm hu⟩

/-- Inside the strict region there is room for independent polynomial losses. -/
theorem separate (ha : 0 < a) (h : 0 < D ∧ 0 < E ∧ δ < D + E) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ quadrant 0,
      kernel a D E δ x ≤ exp (-b * x.1) * exp (-b * x.2) := by
  let u := min D (min E ((D+E-δ)/2))
  have hp : 0 < u := lt_min h.1 (lt_min h.2.1 (half_pos (sub_pos.mpr h.2.2)))
  have hd : u ≤ D := min_le_left _ _
  have he : u ≤ E := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht : u ≤ (D+E-δ)/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨a*u,mul_pos ha hp,fun x hx ↦ ?_⟩
  obtain ⟨hr,hs⟩ := show 0 ≤ x.1 ∧ 0 ≤ x.2 from hx
  rw [kernel,← exp_add,exp_le_exp]
  have hm := mul_le_mul_of_nonneg_left ht ha.le
  rcases le_total x.1 x.2 with hor | hor
  · rw [min_eq_left hor]
    nlinarith only [mul_le_mul_of_nonneg_right hm hr,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd ha.le) (sub_nonneg.mpr hor)]
  · rw [min_eq_right hor]
    nlinarith only [mul_le_mul_of_nonneg_right hm hs,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha.le) (sub_nonneg.mpr hor)]

theorem polynomial_iff (ha : 0 < a) (hR : 0 ≤ R)
    (hm : AEStronglyMeasurable f (volume.restrict (quadrant 0)))
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (k l : ℕ)
    (hl : ∀ x ∈ quadrant R, c * kernel a D E δ x ≤ ‖f x‖)
    (hu : ∀ x ∈ quadrant 0,
      ‖f x‖ ≤ C * (1 + x.1)^k * (1 + x.2)^l * kernel a D E δ x) :
    IntegrableOn f (quadrant 0) ↔ 0 < D ∧ 0 < E ∧ δ < D + E := by
  refine ⟨fun hf ↦ necessary ha hR hf hc hl,fun h ↦ ?_⟩
  obtain ⟨b,hb,hk⟩ := separate ha h
  have hi : Integrable (fun x : ℝ × ℝ ↦ atom k b x.1 * atom l b x.2) :=
    (atom_integrable k hb).mul_prod (atom_integrable l hb)
  apply Integrable.mono' ((hi.const_mul C).integrableOn) hm
  filter_upwards [ae_restrict_mem (measurable_quadrant 0)] with x hx
  obtain ⟨hr,hs⟩ := show 0 ≤ x.1 ∧ 0 ≤ x.2 from hx
  refine (hu x hx).trans ((mul_le_mul_of_nonneg_left (hk x hx) (by positivity)).trans_eq ?_)
  simp only [atom,abs_of_nonneg hr,abs_of_nonneg hs]
  ring

end BMSZ.Analysis.DoubleThreshold
