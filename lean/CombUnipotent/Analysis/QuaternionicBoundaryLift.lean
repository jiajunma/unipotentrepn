import CombUnipotent.Analysis.QuaternionicBoundaryHaar

/-!
# The first and second integrations in Proposition 7.4

The remaining group variable may carry a phase, but for the noncancellation
argument the phase is constant along the group integrated first. No such
condition was needed for divergence of the absolute double integral.
-/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open MeasureTheory Real Filter Set

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} {C B : ℝ}
  (T : Cartan (n := 1) dg (middle.jacobian C)) (U : Cartan (n := 1) dh (outside.jacobian B))

def firstTerm (t : ℝ) (y : H) := RankOne.kernel t (U.coord y 0) ^ 4
def secondTerm (t : ℝ) := RankOne.kernel t 0 ^ 4
def firstLift (t : ℝ) := ∫ y, firstTerm U t y ∂dh
def outer (g : G) := firstLift U (T.coord g 0) * secondTerm (T.coord g 0)

theorem first_pos (t : ℝ) (y : H) : 0 < firstTerm U t y := pow_pos (kernel_pos _ _) _
theorem second_pos (t : ℝ) : 0 < secondTerm t := pow_pos (kernel_pos _ _) _

theorem first_bound (t : ℝ) (y : H) :
    ‖firstTerm U t y‖ ≤ 16 * exp (-4 * mass (U.coord y)) := by
  rw [Real.norm_of_nonneg (first_pos U t y).le,firstTerm,RankOne.mass_one]
  have h := (RankOne.kernel_bounds t (U.coord y 0)).2.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_max_right _ _))) zero_le_two)
  refine (pow_le_pow_left₀ (kernel_pos _ _).le h 4).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul]
  norm_num

theorem second_bound (v : Coord 1) : secondTerm (v 0) ≤ 16 * exp (-4 * mass v) := by
  rw [secondTerm,RankOne.mass_one]
  have h := (RankOne.kernel_bounds (v 0) 0).2.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) zero_le_two)
  refine (pow_le_pow_left₀ (kernel_pos _ _).le h 4).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul]
  norm_num

theorem first_measurable (hU : Measurable U.coord) :
    Measurable (fun p : ℝ × H ↦ firstTerm U p.1 p.2) :=
  (kernel_continuous.measurable.comp
    (measurable_fst.prodMk ((measurable_pi_apply _).comp (hU.comp measurable_snd)))).pow_const 4

theorem second_measurable : Measurable secondTerm :=
  (kernel_continuous.measurable.comp (measurable_id.prodMk measurable_const)).pow_const 4

def outside_density (hB : 0 < B) : Density (n := 1) (2/2) 4 1 (outside.jacobian B) := by
  change Density (n := outside.rank) (2/2) 4 1 (outside.jacobian B)
  rw [show (2 : ℝ)/2 = outside.kind.alpha by rfl,
    show (4 : ℝ) = outside.kind.beta by norm_num [outside,Kind.beta,Kind.mult],
    show (1 : ℝ) = outside.kind.nu outside.dim by
      norm_num [outside,Kind.nu,RootDensity.Signature.dim]]
  exact outside.density hB

def middle_density (hC : 0 < C) : Density (n := 1) (2/2) 4 3 (middle.jacobian C) := by
  change Density (n := middle.rank) (2/2) 4 3 (middle.jacobian C)
  rw [show (2 : ℝ)/2 = middle.kind.alpha by rfl,
    show (4 : ℝ) = middle.kind.beta by norm_num [middle,Kind.beta,Kind.mult],
    show (3 : ℝ) = middle.kind.nu middle.dim by
      norm_num [middle,Kind.nu,RootDensity.Signature.dim]]
  exact middle.density hC

/-- Every first integral is absolutely convergent, before taking the second lift. -/
theorem first_integrable (hB : 0 < B) (hU : Measurable U.coord) (t : ℝ) :
    Integrable (firstTerm U t) dh := by
  have hm := (first_measurable U hU).comp (show Measurable fun y : H ↦ (t,y) by fun_prop)
  simp only [Function.comp_def] at hm
  apply U.decay (outside_density hB).nonneg (firstTerm U t) hm.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 16) 0
    (fun v ↦ -4 * mass v) (by unfold mass; fun_prop) _ (outside_density hB).C
  · intro v
    have hu := (outside_density hB).upper v
    norm_num [rho,RankOne.moment_one] at hu
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add]
    ring_nf
  · intro y
    simpa only [poly,pow_zero,mul_one] using first_bound U t y

theorem firstLift_pos (hB : 0 < B) (hU : Measurable U.coord) (hne : dh ≠ 0) (t : ℝ) :
    0 < firstLift U t := by
  rw [firstLift,integral_pos_iff_support_of_nonneg (fun y ↦ (first_pos U t y).le)
    (first_integrable U hB hU t),
    Set.eq_univ_of_forall (show ∀ y, y ∈ Function.support (firstTerm U t) from
      fun y ↦ (first_pos U t y).ne')]
  exact Measure.measure_univ_pos.mpr hne

variable [SFinite dh]

theorem firstLift_measurable (hU : Measurable U.coord) : Measurable (firstLift U) :=
  (StronglyMeasurable.integral_prod_right (ν := dh) (f := firstTerm U)
    (first_measurable U hU).stronglyMeasurable).measurable

theorem outer_measurable (hT : Measurable T.coord) (hU : Measurable U.coord) :
    Measurable (outer T U) := by
  have ht := (measurable_pi_apply (0 : Fin 1)).comp hT
  exact ((firstLift_measurable U hU).comp ht).mul (second_measurable.comp ht)

omit [SFinite dh] in
theorem outer_nonneg (g : G) : 0 ≤ outer T U g :=
  mul_nonneg (integral_nonneg (fun y ↦ (first_pos U _ y).le)) (second_pos _).le

variable [SFinite dg]

/-- Failure of the second integral in the order used for the double lift. -/
theorem second_diverges (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord) :
    ¬ Integrable (outer T U) dg := by
  intro hi
  let F := fun p : G × H ↦ profile (T.coord p.1 0,U.coord p.2 0)
  apply haar_diverges T U hC hB hT hU F (fun _ _ ↦ Real.norm_of_nonneg (profile_pos _).le)
  have hm : Measurable F :=
    profile_continuous.measurable.comp (show Measurable (fun p : G × H ↦
      (T.coord p.1 0,U.coord p.2 0)) by fun_prop)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun g ↦ ?_),?_⟩
  · exact (first_integrable U hB hU (T.coord g 0)).mul_const (secondTerm (T.coord g 0))
  · apply hi.congr
    filter_upwards with g
    have he (y : H) : ‖F (g,y)‖ = firstTerm U (T.coord g 0) y * secondTerm (T.coord g 0) :=
      Real.norm_of_nonneg (profile_pos _).le
    simp only [he,integral_mul_const,outer,firstLift]

/-- No growth majorant with exponent strictly above 3-4 can control this
coefficient. A continuous seminorm evaluation can be absorbed into b. -/
theorem no_growth (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    {Ξ : Coord 1 → ℝ} (hc : HC (2/2) 4 3 Ξ)
    {η : ℝ} (he : -1 < η) {V : Coord 1 → ℝ} (hv : IsBounded 2 η Ξ V)
    {b : ℝ} (hb : 0 ≤ b) :
    ¬ ∀ g, firstLift U (T.coord g 0) ≤ b * V (T.coord g) := by
  intro hf
  apply second_diverges T U hC hB hT hU
  apply haar_one T (middle_density hC) hc (by norm_num) (by norm_num) hv
    (M := 4) (by linarith) (outer T U) (outer_measurable T U hT hU).aestronglyMeasurable
    (A := 16*b) (by positivity)
  intro g
  rw [Real.norm_of_nonneg (outer_nonneg T U g)]
  have hp : 0 ≤ firstLift U (T.coord g 0) :=
    integral_nonneg (fun y ↦ (first_pos U _ y).le)
  refine (mul_le_mul (hf g) (second_bound _) (second_pos _).le (hp.trans (hf g))).trans_eq ?_
  norm_num
  ring

/-- The full product may carry an arbitrary unit phase, depending on both variables.
This is sufficient for the assertion about (7.8). -/
theorem double_phase (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    (F : G → H → ℂ) (L : G → ℂ)
    (hf : ∀ g y, ‖F g y‖ = firstTerm U (T.coord g 0) y)
    (hl : ∀ g, ‖L g‖ = secondTerm (T.coord g 0)) :
    ¬ Integrable (fun p ↦ F p.1 p.2 * L p.1) (dg.prod dh) := by
  apply haar_diverges T U hC hB hT hU
  intro g y
  simp only [norm_mul,hf,hl]
  rfl

omit [SFinite dg] [SFinite dh] in
/-- With a phase constant on the first integration variable, there is no
cancellation inside the first integral. -/
theorem first_phase (hB : 0 < B) (hU : Measurable U.coord)
    (F : G → H → ℂ) (ξ : G → ℂ)
    (hf : ∀ g y, F g y = ξ g * (firstTerm U (T.coord g 0) y : ℂ)) (g : G) :
    Integrable (F g) dh ∧ (∫ y, F g y ∂dh) = ξ g * (firstLift U (T.coord g 0) : ℂ) := by
  rw [funext (hf g),integral_const_mul,integral_complex_ofReal]
  exact ⟨(first_integrable U hB hU _).ofReal.const_mul _,rfl⟩

omit [SFinite dg] [SFinite dh] in
theorem first_phase_norm (hB : 0 < B) (hU : Measurable U.coord)
    (F : G → H → ℂ) (ξ : G → ℂ) (hξ : ∀ g, ‖ξ g‖ = 1)
    (hf : ∀ g y, F g y = ξ g * (firstTerm U (T.coord g 0) y : ℂ)) (g : G) :
    ‖∫ y, F g y ∂dh‖ = firstLift U (T.coord g 0) := by
  rw [(first_phase T U hB hU F ξ hf g).2,norm_mul,hξ,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ firstLift U (T.coord g 0) from
      integral_nonneg (fun y ↦ (first_pos U _ y).le))]

/-- A unit phase depending on g alone may remain after the first lift.
The second oscillator phase is also unrestricted. -/
theorem second_phase (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    (F : G → H → ℂ) (L ξ : G → ℂ) (hξ : ∀ g, ‖ξ g‖ = 1)
    (hf : ∀ g y, F g y = ξ g * (firstTerm U (T.coord g 0) y : ℂ))
    (hl : ∀ g, ‖L g‖ = secondTerm (T.coord g 0)) :
    ¬ Integrable (fun g ↦ (∫ y, F g y ∂dh) * L g) dg := by
  intro hi
  apply second_diverges T U hC hB hT hU
  apply hi.norm.congr
  filter_upwards with g
  rw [norm_mul,first_phase_norm T U hB hU F ξ hξ hf,hl]
  rfl

/-- Contradiction to the coefficient bound required by Definition 6.9 for the
second lift. The first integral is evaluated on the specified vectors. -/
theorem no_growth_phase (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    {Ξ : Coord 1 → ℝ} (hc : HC (2/2) 4 3 Ξ)
    (F : G → H → ℂ) (ξ : G → ℂ) (hξ : ∀ g, ‖ξ g‖ = 1)
    (hf : ∀ g y, F g y = ξ g * (firstTerm U (T.coord g 0) y : ℂ)) :
    ¬ ∃ (η b : ℝ) (V : Coord 1 → ℝ), -1 < η ∧ 0 ≤ b ∧ IsBounded 2 η Ξ V ∧
      ∀ g, ‖∫ y, F g y ∂dh‖ ≤ b * V (T.coord g) := by
  rintro ⟨η,b,V,he,hb,hv,h⟩
  apply no_growth T U hC hB hT hU hc he hv hb
  intro g
  rw [← first_phase_norm T U hB hU F ξ hξ hf g]
  exact h g

/-- The matching upper comparison on the full chamber. Together with radial_lower
this gives two-sided bounds on the tail in terms of exp(-2|t-r|). -/
theorem radial_upper (hC : 0 < C) (hB : 0 < B)
    {x : ℝ × ℝ} (hx : x ∈ DoubleThreshold.quadrant 0) :
    radial C B x ≤ 2^8 * C * B * DoubleThreshold.kernel 1 2 2 4 x := by
  obtain ⟨ht,hr⟩ := show 0 ≤ x.1 ∧ 0 ≤ x.2 from hx
  have hk := (RankOne.kernel_bounds x.1 x.2).2
  have hl := (RankOne.kernel_bounds x.1 0).2
  rw [abs_of_nonneg ht,abs_of_nonneg hr] at hk
  rw [abs_of_nonneg ht,abs_zero,max_eq_left ht] at hl
  have hp := mul_le_mul (pow_le_pow_left₀ (kernel_pos _ _).le hk 4)
    (pow_le_pow_left₀ (kernel_pos _ _).le hl 4) (pow_pos (kernel_pos _ _) _).le (by positivity)
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ sinh (2*t) ∧ sinh (2*t) ≤ exp (2*t) := by
    rw [sinh_eq]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
    · linarith [exp_pos (2*t),exp_pos (-(2*t))]
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hs x.1 ht).1 (hs x.1 ht).2 3) hC.le
  have hv := mul_le_mul_of_nonneg_left (hs x.2 hr).2 hB.le
  have hj := mul_le_mul hu hv (mul_nonneg hB.le (hs _ hr).1) (by positivity)
  rw [radial,middle_jacobian C _ ht,outside_jacobian B _ hr]
  refine (mul_le_mul hj hp (profile_pos _).le (by positivity)).trans_eq ?_
  simp only [DoubleThreshold.kernel,mul_pow,← exp_natCast_mul]
  rw [show -1 * 2 * x.2 - 1 * 2 * x.1 + 1 * 4 * min x.1 x.2 =
    (3 : ℕ) * (2*x.1) + 2*x.2 + ((4 : ℕ) * -max x.1 x.2 + (4 : ℕ) * -x.1) by
      norm_num
      linear_combination 4 * min_add_max x.1 x.2]
  rw [exp_add,exp_add,exp_add]
  ring

end BMSZ.Analysis.QuaternionicBoundary
