import CombUnipotent.Theory.GoodAbsoluteTensor

/-! # Absorbing the radial exponential into the oscillator decay -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis MeasureTheory
open scoped Classical

variable {G E F U V : Type} [MeasurableSpace G] {dg : Measure G}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {t : G → ℝ} {η : ℝ} {A : G → Pairing E U} {B : G → Pairing F V}
    {a : G → ℝ} {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    {r : Seminorm ℂ U} {s : Seminorm ℂ V} {α N θ : ℝ}

omit [MeasurableSpace G] [TopologicalSpace F] [TopologicalSpace V] in
theorem absorb (θ : ℝ) (h : CoeffBound B q s (fun g ↦ Real.exp (-α * N * t g))) :
    CoeffBound (weight t (α * θ) B) q s (fun g ↦ Real.exp (-α * (N - θ) * t g)) := by
  intro g y v
  change ‖(Real.exp _ : ℂ) * B g y v‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h g y v) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

omit [TopologicalSpace E] [TopologicalSpace U] [TopologicalSpace F] [TopologicalSpace V] in
theorem weighted_measurable (η : ℝ) (ht : Measurable t)
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg)
    (x y u v) : AEStronglyMeasurable (fun g ↦ A g x u * weight t η B g y v) dg := by
  have hw : Measurable fun g ↦ (Real.exp (η * t g) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul ht))
  apply (hw.aestronglyMeasurable.mul (hm x y u v)).congr
  exact Filter.Eventually.of_forall fun g ↦ mul_left_comm _ _ _

variable {m : ℕ} {c ν μ : ℝ} {Ξ J W : Coord m → ℝ}

/-- The threshold uses the actual ordinary convergence margin.
No overconvergence or positivity hypothesis is used. -/
theorem weighted_matrix (X : Input c (c ^ 2) ν μ Ξ J W) (T : Cartan dg J)
    (hw : Measurable W) (ht : Measurable fun g ↦ mass (T.coord g)) (hd : θ < μ + N - ν)
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (hA : CoeffBound A p r (W ∘ T.coord))
    (hB : CoeffBound B q s (fun g ↦ Real.exp (-(c/2) * N * mass (T.coord g))))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ C : ℝ, 0 < C ∧ Nonempty
      (MatrixIntegral dg A (weight (mass ∘ T.coord) (c/2 * θ) B)
        (tensorGauge hp hq) (tensorGauge hr hs) C) := by
  exact lemma_6_11 X T hw (N:=N-θ) (by linarith) hp hq hr hs hA
    (absorb θ (t := mass ∘ T.coord) hB) (weighted_measurable _ ht hm)

end BMSZ.Theory.GoodAbsolute
