import CombUnipotent.Theory.WavefrontColumnBound

/-! # All invariant derivatives pass through integration over a proper family -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f g : G → ℂ} {d : ℝ → G}

variable {P : Type} [TopologicalSpace P] [T2Space P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (dp : Measure P)
    [IsFiniteMeasureOnCompacts dp]
    {a : P → G} (ha : IsProperMap a) {b : P → ℂ} (hb : Continuous b)
    (hf : Continuous f) (hs : HasCompactSupport f)

def average (a : P → G) (b : P → ℂ) (f : G → ℂ) (x : G) :=
  ∫ z, f (a z*x) * b z ∂dp

include ha hb hs

include hf in
theorem continuous [WeaklyLocallyCompactSpace G] [FirstCountableTopology G] :
    Continuous (average dp a b f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S,hS,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨B,hB,h⟩ := compact_majorant dp ha hb hf hs hS
  apply continuousAt_of_dominated (F := fun y z ↦ f (a z*y) * b z)
    (Eventually.of_forall fun y ↦ (integrable dp ha hb hf hs y).aestronglyMeasurable)
    _ hB
  · exact Eventually.of_forall fun z ↦
      ((hf.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousAt
  filter_upwards [hx] with y hy
  exact Eventually.of_forall (h y hy)

include hf in
theorem derivative (hd : Direction d) (hg : Continuous g)
    (h : ∀ x, HasDerivAt (fun t ↦ f (x*d t)) (g x) 0) (x : G) :
    HasDerivAt (fun t ↦ average dp a b f (x*d t)) (average dp a b g x) 0 := by
  have ht := compact_derivative hs hd h
  obtain ⟨S,hS,h₀⟩ := exists_compact_mem_nhds (0 : ℝ)
  have hc : Continuous (fun t ↦ x * d t) := continuous_const.mul hd.cont
  obtain ⟨B,hB,hbound⟩ := compact_majorant dp ha hb hg ht (hS.image hc)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ f (a z*(x*d t)) * b z) (F' := fun t z ↦ g (a z*(x*d t)) * b z)
    h₀ (Eventually.of_forall fun t ↦ (integrable dp ha hb hf hs _).aestronglyMeasurable)
    (integrable dp ha hb hf hs _) (integrable dp ha hb hg ht _).aestronglyMeasurable
    (Eventually.of_forall fun z t h' ↦ hbound _ ⟨t,h',rfl⟩ z) hB
    (Eventually.of_forall fun z t _ ↦ by
      simpa only [mul_assoc] using (along hd h (a z * x) t).mul_const (b z))
  simpa only [average,hd.zero,mul_one] using H.2

theorem jets [WeaklyLocallyCompactSpace G] [FirstCountableTopology G] {n : ℕ}
    (h : Extension.order {d | Direction d} f n) :
    Extension.order {d | Direction d} (average dp a b f) n := by
  induction n generalizing f with
  | zero => exact continuous dp ha hb h hs
  | succ n ih =>
    rw [Extension.order] at h ⊢
    refine ⟨continuous dp ha hb h.1 hs,fun d hd ↦ ?_⟩
    obtain ⟨g,hg,hg'⟩ := h.2 d hd
    have hc : Continuous g := by
      cases n with
      | zero => exact hg
      | succ n => rw [Extension.order] at hg; exact hg.1
    exact ⟨_,ih (compact_derivative hs hd hg') hg,derivative dp ha hb h.1 hs hd hc hg'⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
