import CombUnipotent.Analysis.VacuumBoundary
import CombUnipotent.Analysis.Double

/-!
# The opposite order in Proposition 7.4

The lift of the trivial representation is formed on the ambient group.
We restrict the result to the first outside group. This order also diverges
at the quaternionic equality case, violating the test in Definition 7.2.
-/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open MeasureTheory Real Filter

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} {C B : ℝ}
  (T : Cartan (n := 1) dg (middle.jacobian C)) (U : Cartan (n := 1) dh (outside.jacobian B))

def oppositeTerm (p : G × H) := profile (T.coord p.1 0,U.coord p.2 0)
def oppositeLift (y : H) := ∫ g, oppositeTerm T U (g,y) ∂dg

theorem opposite_measurable (hT : Measurable T.coord) (hU : Measurable U.coord) :
    Measurable (oppositeTerm T U) :=
  profile_continuous.measurable.comp (show Measurable (fun p : G × H ↦
    (T.coord p.1 0,U.coord p.2 0)) by fun_prop)

theorem opposite_nonneg (y : H) : 0 ≤ oppositeLift T U y :=
  integral_nonneg (fun _ ↦ (profile_pos _).le)

theorem opposite_inner (hC : 0 < C) (hT : Measurable T.coord) (y : H) :
    Integrable (fun g ↦ oppositeTerm T U (g,y)) dg := by
  have hm : Measurable (fun g ↦ oppositeTerm T U (g,y)) :=
    profile_continuous.measurable.comp (show Measurable fun g ↦
      (T.coord g 0, U.coord y 0) by fun_prop)
  apply T.decay (middle_density hC).nonneg _ hm.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 256) 0
    (fun v ↦ -8 * mass v) (by unfold mass; fun_prop) _ (middle_density hC).C
  · intro v
    have hu := (middle_density hC).upper v
    norm_num [rho,RankOne.moment_one] at hu
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add]
    ring_nf
  · intro g
    rw [Real.norm_of_nonneg (show 0 ≤ oppositeTerm T U (g,y) from (profile_pos _).le)]
    have h := (RankOne.kernel_bounds (T.coord g 0) (U.coord y 0)).2.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) zero_le_two)
    refine (mul_le_mul (pow_le_pow_left₀ (kernel_pos _ _).le h 4) (second_bound (T.coord g))
      (second_pos _).le (by positivity)).trans_eq ?_
    rw [mul_pow,← exp_natCast_mul,RankOne.mass_one,poly,pow_zero,mul_one,
      mul_mul_mul_comm,← exp_add]
    norm_num
    ring_nf

variable [SFinite dg] [SFinite dh]

theorem opposite_diverges (hC : 0 < C) (hB : 0 < B) (hT : Measurable T.coord)
    (hU : Measurable U.coord) : ¬ Integrable (oppositeLift T U) dh := by
  intro hi
  apply haar_diverges T U hC hB hT hU (oppositeTerm T U)
    (fun _ _ ↦ Real.norm_of_nonneg (profile_pos _).le)
  apply (integrable_prod_iff' (opposite_measurable T U hT hU).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (opposite_inner T U hC hT),hi.congr ?_⟩
  filter_upwards with y
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg
    (show 0 ≤ oppositeTerm T U (_,y) from (profile_pos _).le)).symm)

/-- No pair of growth exponents meeting Definition 7.2 can control
the trivial source and the restricted lifted coefficient. -/
theorem opposite_no_pair (hC : 0 < C) (hB : 0 < B) (hT : Measurable T.coord)
    (hU : Measurable U.coord) {Ξ : Coord 1 → ℝ} {Ξ' : Coord 2 → ℝ}
    (hc : HC (2/2) 4 1 Ξ) (hc' : HC (2/2) 4 5 Ξ')
    {μ η : ℝ} (hs : -4 < μ + η) {F : Coord 1 → ℝ} {V : Coord 2 → ℝ}
    (hf : IsBounded 2 μ Ξ F) (hv : IsBounded 2 η Ξ' V) (hpos : ∀ t, 0 ≤ V t)
    {b : ℝ} (hb : 0 ≤ b) :
    ¬ ∀ y, oppositeLift T U y ≤ b * (F (U.coord y) * V (pad 1 (U.coord y))) := by
  intro h
  apply opposite_diverges T U hC hB hT hU
  have hm : StronglyMeasurable (oppositeLift T U) :=
    (opposite_measurable T U hT hU).stronglyMeasurable.integral_prod_left'
  have hi := restricted_integral (m := 1) (N'' := 4) U (outside_density hB) (by norm_num) hc
    (by rw [show (1:ℝ)+4=5 by norm_num]; exact hc') hf hv hpos hs (fun y ↦ (oppositeLift T U y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hm.measurable).aestronglyMeasurable hb (fun y ↦ by
      rw [Complex.norm_real,Real.norm_of_nonneg (opposite_nonneg T U y)]
      exact h y)
  exact hi.re


variable {D E F X Y : Type*}
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup X] [AddCommGroup Y]
  [Module ℂ E] [Module ℂ F] [Module ℂ X] [Module ℂ Y]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace Y]
  {A : G → Pairing E X} {W : G → Pairing F Y}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor X Y)}
  {c : ℝ} (I : MatrixIntegral dg A W p q c)
  (x : E) (u : X) (z : F) (v : Y) (hx : ∀ g, A g x u = 1)
  (ι : H → D) (σ : D → F →L[ℂ] F)
  (ξ : H → ℂ) (hξ : ∀ y, ‖ξ y‖ = 1)
  (hW : ∀ y g, ∃ w w' : ℂ,
    Vacuum.CartanValue 2 0 0 (T.coord g) (U.coord y) (ξ y) w ∧
    Vacuum.CartanValue 2 0 0 (T.coord g) (0 : Coord 1) 1 w' ∧
    W g (σ (ι y) z) v = w * w')

include hx hW hξ in
omit [SFinite dg] [SFinite dh] in
/-- The tensor product identity after (7.8) supplies the two Cartan values.
A phase depending only on the restricted group variable is harmless. -/
theorem opposite_quotient (y : H) :
    ‖Pairing.reduce I.form (I.form.ker.mkQ (pureTensor x (σ (ι y) z)))
      (I.form.flip.ker.mkQ (pureTensor u v))‖ = oppositeLift T U y := by
  rw [Pairing.reduce_mk,I.formula]
  have he (g : G) : A g x u * W g (σ (ι y) z) v = ξ y * (oppositeTerm T U (g,y) : ℂ) := by
    obtain ⟨w,w',hw,hw',he⟩ := hW y g
    rw [hx,one_mul,he,hw.rank_one,hw'.rank_one,one_mul,mul_assoc,oppositeTerm,profile,
      Complex.ofReal_mul]
    rfl
  simp_rw [he]
  rw [integral_const_mul,integral_complex_ofReal,norm_mul,hξ,one_mul,Complex.norm_real]
  exact Real.norm_of_nonneg (opposite_nonneg T U y)

include hx hW hξ in
/-- Proposition 7.4, fourth assertion. The inclusion of the first outside
group into the ambient group adds one zero Cartan coordinate. The test
rules out every admissible choice of the two exponents. -/
theorem opposite_no_convergence (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    {Ξ : Coord 1 → ℝ} {Ξ' : Coord 2 → ℝ} (hc : HC (2/2) 4 1 Ξ) (hc' : HC (2/2) 4 5 Ξ')
    (R : D → Coord 2) (hr : ∀ y, R (ι y) = pad 1 (U.coord y)) :
    ¬ ∃ (μ η a : ℝ) (M : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
      IsBounded 2 μ Ξ M ∧ (∀ y, 1 ≤ a * M (U.coord y)) ∧
      Nonempty (ReducedBound I.form
        (fun d ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ d)) R 2 η Ξ') := by
  rintro ⟨μ,η,a,M,hη,ha,hm,h1,⟨L⟩⟩
  let α := I.form.ker.mkQ (pureTensor x z)
  let β := I.form.flip.ker.mkQ (pureTensor u v)
  apply opposite_no_pair T U hC hB hT hU hc hc' hη hm L.growth (fun t ↦ (L.pos t).le)
    (mul_nonneg ha (mul_nonneg (apply_nonneg L.P α) (apply_nonneg L.Q β)))
  intro y
  have h := L.estimate (ι y) α β
  dsimp only [α,β] at h
  rw [L.act_mk,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,
    opposite_quotient T U I x u z v hx ι σ ξ hξ hW,hr] at h
  have ht := mul_le_mul (h1 y) h (opposite_nonneg T U y) (zero_le_one.trans (h1 y))
  rw [one_mul] at ht
  exact ht.trans_eq (by dsimp only [α,β]; ring)

end BMSZ.Analysis.QuaternionicBoundary
