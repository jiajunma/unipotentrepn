import CombUnipotent.Analysis.ActualExtensionRestriction
import CombUnipotent.Analysis.MatrixHaar

/-!
# Lemma 7.3 with no regularity condition on the two original majorants

A positive continuous radial envelope is available for each bound of
Definition 6.5. We use it after the chamber-safe inclusion of §7.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity Real MeasureTheory

/-- The numerical growth condition always supplies a continuous,
everywhere positive majorant with the same exponent. -/
theorem regularize {n : ℕ} {c b ν μ : ℝ} {Ξ U : Coord n → ℝ}
    (hc : 0 ≤ c) (H : HC (c/2) b ν Ξ) (h : IsBounded c μ Ξ U) :
    ∃ W : Coord n → ℝ, Continuous W ∧ (∀ t, 0 < W t) ∧
      (∀ t, U t ≤ W t) ∧ IsBounded c μ Ξ W := by
  obtain ⟨A,k,hA,hu⟩ := (isBounded_iff hc H).mp h
  refine ⟨fun t ↦ A * poly k t * exp (growth (c/2) b ν μ t),?_,?_,hu,
    (isBounded_iff hc H).mpr ⟨A,k,hA,fun _ ↦ le_rfl⟩⟩
  · unfold poly growth rho mass moment
    fun_prop
  · intro t
    have h0 := mass_nonneg t
    unfold poly
    positivity

variable {a b o : Signature} {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {Ξ J U : Coord a.rank → ℝ} {Ξ' V : Coord o.rank → ℝ} {μ η : ℝ}

theorem Ambient.product (h : Ambient a b o)
    (T : Cartan dg J) (Y : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (H : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ)
    (H' : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ')
    (ht : Measurable T.coord) (hu : IsBounded a.kind.mult μ Ξ U)
    (hv : IsBounded o.kind.mult η Ξ' V) (hd : -(b.dim : ℝ) < μ + η) :
    ∃ W Z : Coord a.rank → ℝ,
      (∀ t, U t ≤ W t) ∧ (∀ t, V (embed h.rank t) ≤ Z t) ∧
      (∀ t, 0 < W t * Z t) ∧ Integrable (fun g ↦ W (T.coord g) * Z (T.coord g)) dg := by
  have hc : 0 < a.kind.mult := by linarith [show 0 < a.kind.mult/2 from a.kind.alpha_pos]
  obtain ⟨W,hW,hw,hU,h₁⟩ := regularize hc.le H hu
  obtain ⟨Z,hZ,hz,hV,h₂⟩ := regularize hc.le H (h.restrict H H' hv)
  have hp (t) : 0 < W t * Z t := mul_pos (hw _) (hz _)
  have hm : Measurable fun g ↦ W (T.coord g) * Z (T.coord g) :=
    (hW.measurable.comp ht).mul (hZ.measurable.comp ht)
  have hi : Integrable (fun g ↦ ((W (T.coord g) * Z (T.coord g) : ℝ) : ℂ)) dg := by
    refine haar_two T Y H hc h₁ h₂ (fun t ↦ (hz t).le) (M := 0) (by linarith)
      _ (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
      (A := 1) zero_le_one ?_
    intro g
    rw [Complex.norm_real,Real.norm_of_nonneg (hp (T.coord g)).le]
    simp
  exact ⟨W,Z,hU,hV,hp,hi.re⟩

variable {E F X Y : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {p : Seminorm ℂ E} {q : Seminorm ℂ X} {r : Seminorm ℂ F} {s : Seminorm ℂ Y}
  {A : G → Pairing E F} {B : G → Pairing X Y}

/-- The restriction uses the unsigned padded coordinates. Joint continuity
and the full integral on completed tensors are in the resulting MatrixIntegral. -/
theorem lemma_7_3 (h : Ambient a b o)
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (H : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ)
    (H' : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ')
    (ht : Measurable T.coord) (hu : IsBounded a.kind.mult μ Ξ U)
    (hv : IsBounded o.kind.mult η Ξ' V) (hd : -(b.dim : ℝ) < μ + η)
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r (U ∘ T.coord))
    (hb : CoeffBound B q s (fun g ↦ V (embed h.rank (T.coord g))))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty
      (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs) C) := by
  obtain ⟨W,Z,hU,hV,hpos,hi⟩ := h.product T D H H' ht hu hv hd
  have h₁ : CoeffBound A p r (W ∘ T.coord) :=
    fun g x u ↦ (ha g x u).trans (mul_le_mul_of_nonneg_left (hU _)
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  have h₂ : CoeffBound B q s (Z ∘ T.coord) :=
    fun g y v ↦ (hb g y v).trans (mul_le_mul_of_nonneg_left (hV _)
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  have h0 (g : G) := (hpos (T.coord g)).le
  exact ⟨_,integral_nonneg h0,matrix_integral_of_integrable hp hq hr hs h₁ h₂ h0 hm hi⟩

end BMSZ.Analysis.ActualExtension
