import CombUnipotent.Analysis.NativeGramKernel

/-! # An invariant form from a finite separating family in the dual -/

noncomputable section
namespace BMSZ.Analysis.Positive.CoefficientGram
open MeasureTheory SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  {dg : Measure G} {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] {π : G →* (E →L[ℂ] E)}
  (J : Pairing E V) (s : Finset V)

def Integrated (dg : Measure G) (π : G →* (E →L[ℂ] E)) (F : Form E) : Prop :=
  Continuous (fun z : E × E ↦ F z.1 z.2) ∧
    ∀ x y, Integrable (fun g ↦ product J s (π g x) (π g y)) dg ∧
      F x y = ∫ g, product J s (π g x) (π g y) ∂dg

def atPoint (π : G →* (E →L[ℂ] E)) (g : G) : Pairing E (Bar E) :=
  LinearMap.mk₂ ℂ (fun x y ↦ pair J s (π g x) (QuotientDual.conjugateAction π g y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem integrate (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hc : ∀ v, Continuous fun x ↦ J x v)
    {f : G → ℝ} (hi : Integrable (fun g ↦ (f g)^2) dg)
    {D : ℝ} {p : Seminorm ℂ E} {q : Seminorm ℂ V} (hp : Continuous p)
    (h : ∀ g x v, ‖J (π g x) v‖ ≤ D * p x * q v * f g) :
    ∃ F, Integrated J s dg π F := by
  let a := constant s D q
  have hi' : Integrable (fun g ↦ a * (f g * f g)) dg := by
    simpa only [sq] using hi.const_mul a
  have hq : Continuous (p.comp (ofBar (E := E)).toLinearMap) := hp.comp ofBar.continuous
  have hb (g x y) : ‖atPoint J s π g x y‖ ≤ a * (f g * f g) * p x * p (ofBar y) :=
    (estimate J s h (ofBar y) x g g).trans_eq (mul_right_comm _ _ _)
  have hm (x y) : AEStronglyMeasurable (fun g ↦ atPoint J s π g x y) dg :=
    ((product_cont J s hc).comp ((hπ (ofBar y)).prodMk (hπ x))).aestronglyMeasurable
  obtain ⟨B,hB,hb'⟩ := integrate_dominated (atPoint J s π) hp hq hi' hb hm
  exact ⟨realize B toBar, realize_continuous hB _, fun x y ↦
    ⟨(hb' y (toBar x)).1, (hb' y (toBar x)).2.2⟩⟩

variable {J s} {F : Form E}

omit [TopologicalSpace G] [BorelSpace G] in
theorem Integrated.diagonal (a : Integrated J s dg π F) (x : E) :
    Integrable (fun g ↦ size J s (π g x)) dg ∧
      F x x = ((∫ g, size J s (π g x) ∂dg : ℝ) : ℂ) := by
  obtain ⟨hi,he⟩ := a.2 x x
  simp_rw [product_self] at hi he
  rw [integral_complex_ofReal] at he
  exact ⟨hi.re, he⟩

omit [BorelSpace G] in
theorem Integrated.unitary [MeasurableMul G] [dg.IsMulRightInvariant] [dg.IsOpenPosMeasure]
    (a : Integrated J s dg π F)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hc : ∀ v, Continuous fun x ↦ J x v)
    (sep : ∀ x : E, x ≠ 0 → ∃ g, ∃ v ∈ s, J (π g x) v ≠ 0) :
    UnitaryForm (fun g ↦ π g) F := by
  refine ⟨a.1, hermitian ?_, ?_, ?_⟩
  · intro x
    rw [(a.diagonal x).2]
    exact ⟨integral_nonneg fun g ↦ size_nonneg J s _, rfl⟩
  · intro x hx
    obtain ⟨g,v,hv,hg⟩ := sep x hx
    obtain ⟨hi,he⟩ := a.diagonal x
    rw [he, Complex.ofReal_re]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := g)
      ((size_cont J s hc).comp (hπ x)) hi (fun _ ↦ size_nonneg J s _)
      (size_pos J s _ hv hg).ne'
  intro t x y
  rw [(a.2 (π t x) (π t y)).2, (a.2 x y).2, ← integral_mul_right_eq_self
    (fun g ↦ product J s (π g x) (π g y)) t]
  simp_rw [map_mul]
  rfl

end BMSZ.Analysis.Positive.CoefficientGram
