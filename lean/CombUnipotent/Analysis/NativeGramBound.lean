import CombUnipotent.Analysis.NativeGramIntegral
import CombUnipotent.Analysis.NativeSphericalConvolution

/-! # Diagonal bound for the form defined by square-integrable coefficients -/

noncomputable section
namespace BMSZ.Analysis.Positive.CoefficientGram
open MeasureTheory

variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  {dg : Measure G} [SigmaFinite dg] {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] {π : G →* (E →L[ℂ] E)}
  {J : Pairing E V} {s : Finset V} {F : Form E}
  {f Z : G → ℝ}

theorem Integrated.weighted (a : Integrated J s dg π F)
    (U : UnitaryForm (fun g ↦ π g) F) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hc : Continuous Z) (hn : ∀ t, 0 ≤ Z t) (hf : ∀ t, 0 ≤ f t)
    (hi : Integrable (fun z : G × G ↦ f z.1 * f (z.1*z.2) * Z z.2) (dg.prod dg))
    {D : ℝ} {p : Seminorm ℂ E} {q : Seminorm ℂ V} (hp : Continuous p)
    (h : ∀ g x v, ‖J (π g x) v‖ ≤ D * p x * q v * f g) :
    DiagonalBound dg Z π J F := by
  let B (t : G) := ∫ g, f g * f (g*t) * Z t ∂dg
  let C := constant s D q
  have hB : Integrable B dg := hi.integral_prod_right
  have hC : 0 ≤ C := constant_nonneg _ _ _
  have hb (t) : 0 ≤ B t :=
    integral_nonneg fun g ↦ mul_nonneg (mul_nonneg (hf _) (hf _)) (hn _)
  refine ⟨(∫ t, B t ∂dg) * C, p, mul_nonneg (integral_nonneg hb) hC,
    hp, fun x _ _ ↦ ?_⟩
  have hu : ∀ᵐ t ∂dg, Z t * absCoeff π F x t ≤ B t * (C * (p x)^2) := by
    filter_upwards [hi.prod_left_ae] with t ht
    obtain ⟨hg,he⟩ := a.2 x (π t x)
    rw [absCoeff, he]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hn t)).trans
    unfold B
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_mono (hg.norm.const_mul _) (ht.mul_const _)
    intro g
    have hd := estimate J s h x x g (g*t)
    rw [map_mul] at hd
    exact (mul_le_mul_of_nonneg_left hd (hn t)).trans_eq (by unfold C; ring)
  have hw : Integrable (fun t ↦ B t * (C * (p x)^2)) dg := hB.mul_const _
  have hx : Integrable (fun t ↦ Z t * absCoeff π F x t) dg := by
    refine hw.mono' (hc.mul (absCoeff_cont U hπ x)).aestronglyMeasurable ?_
    filter_upwards [hu] with t ht
    rw [Real.norm_of_nonneg
      (show 0 ≤ Z t * absCoeff π F x t from mul_nonneg (hn t) (norm_nonneg _))]
    exact ht
  exact ⟨hx,(integral_mono_ae hx hw hu).trans_eq (by rw [integral_mul_const, mul_assoc])⟩

theorem exists_unitary [MeasurableMul G] [dg.IsMulRightInvariant] [dg.IsOpenPosMeasure]
    (hπ : ∀ x, Continuous fun g ↦ π g x) (hc : ∀ v, Continuous fun x ↦ J x v)
    (sep : ∀ x : E, x ≠ 0 → ∃ g, ∃ v ∈ s, J (π g x) v ≠ 0)
    (hZ : Continuous Z) (hn : ∀ t, 0 ≤ Z t) (hf : ∀ t, 0 ≤ f t)
    (hs : Integrable (fun g ↦ (f g)^2) dg)
    (hi : Integrable (fun z : G × G ↦ f z.1 * f (z.1*z.2) * Z z.2) (dg.prod dg))
    {D : ℝ} {p : Seminorm ℂ E} {q : Seminorm ℂ V} (hp : Continuous p)
    (h : ∀ g x v, ‖J (π g x) v‖ ≤ D * p x * q v * f g) :
    ∃ F, UnitaryForm (fun g ↦ π g) F ∧ DiagonalBound dg Z π J F := by
  obtain ⟨F,hF⟩ := integrate J s hπ hc hs hp h
  have U := hF.unitary hπ hc sep
  exact ⟨F,U,hF.weighted U hπ hZ hn hf hi hp h⟩

end BMSZ.Analysis.Positive.CoefficientGram
