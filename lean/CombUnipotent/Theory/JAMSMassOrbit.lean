import CombUnipotent.Theory.JAMSMassLine

/-! # The mixed orbit derivative and removal of a uniform cutoff -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_cutoff_removal  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {b : G → ℝ} (hb : Continuous b) (h0 :
    ∀ g, 0 ≤ b g) {M : ℝ} (ht : 0 ≤ M) (hu : ∀ δ : ℝ, 0 < δ → (∫ g, cutWeight w δ g ^2 * b g ∂μ) ≤
    M) :
    Integrable (fun g ↦ w g ^ 2 * b g) μ ∧ (∫ g, w g ^2 * b g ∂μ) ≤ M := by
  apply mass_integrable_of_bound μ (a := fun g ↦ w g ^ 2 * b g) (M := M)
    ((hw.pow 2).mul hb).measurable
    (fun g ↦ mul_nonneg (sq_nonneg _) (h0 g)) ht
  exact mass_fatou_bound μ (f := fun δ g ↦ cutWeight w δ g ^ 2 * b g)
    (a := fun g ↦ w g ^ 2 * b g) (M := M)
    (fun δ _ g ↦ mul_nonneg (sq_nonneg _) (h0 g))
    (fun δ hd ↦ mass_cut_square_integrable μ hw hk hd hb)
    (mass_cut_square_measurable hw hb) hu (mass_cut_square_limit hp b)

theorem mass_diagonal_continuous {G : Type} [TopologicalSpace G] {V : Type} [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {B :
    Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) {u : G → V} (hu : Continuous u) :
    Continuous (massDiagonal B u) := by
  exact Complex.continuous_re.comp (hc.comp (hu.prodMk hu))

theorem mass_diagonal_nonneg {G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form
    V} (hb : ∀ x, Positive.Nonnegative (B x x)) (u : G → V) (g : G) :
    0 ≤ massDiagonal B u g := by
  exact (hb (u g)).1

theorem mass_line_add {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (R F :
    Module.End ℂ V) (hr : Continuous R) (hf : Continuous F) [IsTopologicalAddGroup V] :
    Continuous (R+F : Module.End ℂ V) := by
  exact hr.add hf

theorem mass_line_inverse {G : Type} [Group G] [TopologicalSpace G] {h : ℝ → G} (hd :
    OpenCell.Compact.Direction h) :
    ∀ t, h (-t) = (h t)⁻¹ := by
  exact fun t ↦ (inverse_direction hd t).symm

theorem mass_mixed_continuous {G : Type} [TopologicalSpace G] {V : Type} [AddCommGroup V] [Module ℂ
    V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {B : Positive.Form V}
    (hc : Continuous fun z : V × V ↦ B z.1 z.2) (F : Module.End ℂ V) (hF : Continuous F) {u : G →
    V} (hu : Continuous u) :
    Continuous (massMixed B F u) := by
  exact hc.comp (hu.prodMk (hF.comp hu))

theorem mass_orbit_derivative {G : Type} [Group G] [TopologicalSpace G] {X : Action G} (ho : ∀ v,
    Continuous fun g ↦ X.act g v) {B : Positive.Form X.V} (hc : Continuous fun z : X.V × X.V ↦ B
    z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) {F : Module.End ℂ X.V} (hF : Continuous F) {H
    : Module.End ℂ X.V} {h : ℝ → G} (hd : OpenCell.Compact.Direction h) (hf : WeakFlow (fun t ↦
    operators X (h t)) H) (v : X.V) (t : ℝ) (g : G) :
    HasDerivAt (fun s ↦ massMixed B F (fun g ↦ X.act g v) (h s * g)) (massVelocity B F H (fun g
      ↦ X.act g v) (h t * g)) t := by
  have he (s : ℝ) : X.act (h s * g) v = operators X (h s) (X.act g v) := by
    rw [map_mul]
    rfl
  simp only [massMixed, massVelocity, he]
  exact mass_form_derivative B hf (fun x ↦ (ho x).comp hd.cont) hc hb F hF (X.act g v) t

theorem mass_velocity_continuous {G : Type} [TopologicalSpace G] {V : Type} [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {B :
    Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (F H : Module.End ℂ V) (hF :
    Continuous F) (hH : Continuous H) {u : G → V} (hu : Continuous u) :
    Continuous (massVelocity B F H u) := by
  exact (hc.comp ((hH.comp hu).prodMk (hF.comp hu))).add (hc.comp (hu.prodMk (hF.comp (hH.comp hu))))

theorem mass_velocity_value {G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form
    V) (R F : Module.End ℂ V) (u : G → V) (g : G) :
    (massVelocity B F (R+F) u g).re + (massVelocity B F (Complex.I • (R-F)) u g).im = 2 *
      (massDiagonal B (F ∘ u) g + (B (u g) (F (R (u g)))).re) := by
  exact mass_velocity_pair B R F (u g)

theorem mass_young_pair {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (x y : V) (t s : ℝ) :
    t*s*(|(B x y).re|+|(B x y).im|) ≤ t ^ 2 * (B x x).re + s ^ 2 * (B y y).re := by
  have h := mass_square_abs (t:=t) (fun z ↦ mass_square_re B hp x y z s)
  have h' := mass_square_abs (t:=t) (s:=s) (a:=(B x x).re) (b:=(B y y).re)
    (u:= -(B x y).im) (fun z ↦ by
      linarith only [mass_square_im B hp x y z s])
  rw [abs_neg] at h'
  linarith only [h,h']

theorem mass_line_sub {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (R F : Module.End ℂ V) (hr : Continuous R) (hf :
    Continuous F) :
    Continuous (Complex.I • (R-F) : Module.End ℂ V) := by
  change Continuous (fun x : V ↦ Complex.I • (R x - F x))
  exact (continuous_const : Continuous (fun _ : V ↦ Complex.I)).smul (hr.sub hf)

end BMSZ.Theory.Paper.JAMS
