import CombUnipotent.Analysis.NativeMeanBound

/-! # Integrating a radial weight against an absolute matrix coefficient -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  [dg.IsMulRightInvariant]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] {dk : Measure K} [dk.IsHaarMeasure]
  [IsProbabilityMeasure dk] [dk.IsInvInvariant]

variable {Z B : G → ℝ}

omit [T2Space G] [CompactSpace K] [dk.IsInvInvariant] [dk.IsHaarMeasure] in
theorem radial_mean_integral (M : MeanMajorant dk B)
    (hZ : Continuous Z) (hZp : ∀ g, 0 ≤ Z g)
    (hK : ∀ g (s : K × K), Z (compactPair g s) = Z g)
    (hi : Integrable (fun g ↦ Z g * B g) dg)
    {f : G → ℝ} (hf : Continuous f) (hp : ∀ g, 0 ≤ f g)
    {c : ℝ} (hc : ∀ g, f g ≤ c * B g) :
    Integrable (fun g ↦ Z g * doubleMean dk f g) dg ∧
    (∫ g, Z g * doubleMean dk f g ∂dg) = ∫ g, Z g * f g ∂dg := by
  let w (g : G) := Z g * f g
  let F (g : G) (s : K × K) := w (compactPair g s)
  have hF : Integrable (Function.uncurry F) (dg.prod (dk.prod dk)) := by
    have h : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F w compactPair
      fun_prop
    refine ((hi.const_mul c).comp_fst (dk.prod dk)).mono' h.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖Z _ * f (compactPair p.1 p.2)‖ ≤ c * (Z p.1 * B p.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZp _) (hp _))]
    apply (mul_le_mul_of_nonneg_left (hc _) (hZp _)).trans_eq
    rw [hK, M.radial, mul_left_comm]
  have he (g : G) : Z g * doubleMean dk f g = ∫ s, F g s ∂dk.prod dk := by
    rw [doubleMean, ← integral_const_mul]
    simp only [F,w,hK]
  simp_rw [he]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  have hw (s : K × K) : (∫ g, F g s ∂dg) = ∫ g, w g ∂dg := by
    unfold F compactPair
    rw [integral_mul_left_eq_self (fun x ↦ w (x * s.2)) (s.1 : G),
      integral_mul_right_eq_self w (s.2 : G)]
  simp only [hw, integral_const, probReal_univ, one_smul, w]

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : G →* (E →L[ℂ] E)} {A : Form E}

theorem UnitaryForm.radial_bound (U : UnitaryForm (fun g ↦ π g) A)
    (hπ : ∀ x, Continuous fun g ↦ π g x) (M : MeanMajorant dk B)
    (hZ : Continuous Z) (hZp : ∀ g, 0 ≤ Z g)
    (hK : ∀ g (s : K × K), Z (compactPair g s) = Z g)
    (hi : Integrable (fun g ↦ Z g * B g) dg)
    (x : E) {c : ℝ} (hc : ∀ g, absCoeff π A x g ≤ c * B g) :
    (∫ g, Z g * absCoeff π A x g ∂dg) ≤ (A x x).re * ∫ g, Z g * B g ∂dg := by
  obtain ⟨hf,he⟩ := radial_mean_integral M hZ hZp hK hi (absCoeff_cont U hπ x)
    (fun _ ↦ norm_nonneg _) hc
  rw [← he, ← integral_const_mul]
  apply integral_mono hf (hi.const_mul _)
  intro g
  change _ ≤ (A x x).re * (Z g * B g)
  rw [mul_left_comm (A x x).re]
  exact mul_le_mul_of_nonneg_left (U.doubleMean_bound hπ M x hc g) (hZp g)

end BMSZ.Analysis.Positive
