import CombUnipotent.Analysis.OpenCellFrechetIntegral

/-!
# Continuous integrals depending on an external parameter

A different integrable majorant may be used for every seminorm. The
limit is continuous in the original topology, not only weakly continuous.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory Filter
open scoped Topology Classical

variable {X G E : Type*} [MeasurableSpace G] {μ : Measure G}
  [AddCommGroup E] [Module ℂ E] {v w : G → E} {u : X → G → E}

section
variable [TopologicalSpace E]

theorem SummableIn.of_bound (hm : StronglyMeasurable v)
    (h : ∀ p : Seminorm ℂ E, Continuous p →
      ∃ a : G → ℝ, Integrable a μ ∧ ∀ g, p (v g) ≤ a g) : SummableIn μ v := by
  refine ⟨hm,fun p hp ↦ ?_⟩
  obtain ⟨a,ha,hh⟩ := h p hp
  exact ha.mono' (hp.comp_stronglyMeasurable hm).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ by
      rw [Real.norm_of_nonneg (apply_nonneg p _)]
      exact hh g)

theorem SummableIn.of_compact [TopologicalSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] [TopologicalSpace.PseudoMetrizableSpace E]
    [IsFiniteMeasureOnCompacts μ] (hc : Continuous v) (hs : HasCompactSupport v) :
    SummableIn μ v :=
  ⟨hc.stronglyMeasurable,fun p hp ↦
    (hp.comp hc).integrable_of_hasCompactSupport (hs.comp_left (map_zero p))⟩

/-- Simultaneous control of the slices for each continuous seminorm. -/
structure Dominated (μ : Measure G) (u : X → G → E) : Prop where
  measurable : ∀ x, StronglyMeasurable (u x)
  bound : ∀ p : Seminorm ℂ E, Continuous p →
    ∃ a : G → ℝ, Integrable a μ ∧ ∀ x g, p (u x g) ≤ a g

theorem Dominated.summable (h : Dominated μ u) (x : X) : SummableIn μ (u x) := by
  apply SummableIn.of_bound (h.measurable x)
  intro p hp
  obtain ⟨a,ha,hh⟩ := h.bound p hp
  exact ⟨a,ha,hh x⟩

omit [TopologicalSpace E] in
theorem sub_le (p : Seminorm ℂ E) (x y : E) : p (x - y) ≤ p x + p y := by
  simpa [sub_eq_add_neg] using map_add_le_add p x (-y)

variable [IsTopologicalAddGroup E]

theorem SummableIn.sub (hv : SummableIn μ v) (hw : SummableIn μ w) :
    SummableIn μ (v - w) := by
  apply SummableIn.of_bound (hv.measurable.sub hw.measurable)
  intro p hp
  exact ⟨_,(hv.bound p hp).add (hw.bound p hp),fun g ↦ sub_le p _ _⟩

omit [IsTopologicalAddGroup E] in
theorem Represents.sub {y z : E} (hy : Represents μ v y) (hz : Represents μ w z) :
    Represents μ (v - w) (y - z) := by
  intro L
  simp only [Pi.sub_apply,map_sub,(hy L).2,(hz L).2]
  exact ⟨(hy L).1.sub (hz L).1,(integral_sub (hy L).1 (hz L).1).symm⟩

end

variable [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [CompleteSpace E] [SigmaFinite μ]

def Dominated.average (h : Dominated μ u) (x : X) : E := (h.summable x).integral

theorem Dominated.continuous [TopologicalSpace X] [FirstCountableTopology X]
    (h : Dominated μ u) (hc : ∀ g, Continuous (fun x ↦ u x g)) : Continuous h.average := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).mpr
  rintro ⟨p,hp⟩ ε hε
  obtain ⟨a,ha,hh⟩ := h.bound p hp
  let D := fun y g ↦ p (u y g - u x g)
  have ht : Tendsto (fun y ↦ ∫ g, D y g ∂μ) (𝓝 x) (𝓝 0) := by
    have hmeas (y : X) : AEStronglyMeasurable (D y) μ :=
      (((h.summable y).sub (h.summable x)).bound p hp).aestronglyMeasurable
    have hb (y : X) (g : G) : ‖D y g‖ ≤ (a + a) g := by
      rw [Real.norm_of_nonneg (apply_nonneg p _)]
      exact (sub_le p _ _).trans (add_le_add (hh y g) (hh x g))
    have hl (g : G) : Tendsto (fun y ↦ D y g) (𝓝 x) (𝓝 0) := by
      have h' := (hp.comp ((hc g).sub (continuous_const (y := u x g)))).tendsto x
      simpa [D,Function.comp_def] using h'
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (a+a) (μ := μ) (l := 𝓝 x)
        (F := D) (f := fun _ ↦ 0) (Eventually.of_forall hmeas)
        (Eventually.of_forall fun y ↦ Eventually.of_forall (hb y)) (ha.add ha)
        (Eventually.of_forall hl))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy
  exact ((((h.summable y).represents.sub (h.summable x).represents).bound
    ((h.summable y).sub (h.summable x)) hp)).trans_lt hy

end BMSZ.Analysis.OpenCell.Frechet
