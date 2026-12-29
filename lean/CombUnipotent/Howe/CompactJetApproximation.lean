import CombUnipotent.Howe.CompactJetProjection

/-!
# Density of actual jets in the weak domain

A single directed family of projections converges to the identity
on every vector of the Hilbert completion and hence on every jet.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E H ι : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (j : E →L[ℂ] H) (D : ι → E →L[ℂ] E)

variable {F : Type} (e : F → E) (hd : DenseRange (j ∘ e))
  (W : Finset F → Submodule ℂ E) [∀ s, FiniteDimensional ℂ (W s)]
  (he : ∀ s, ∀ x ∈ s, e x ∈ W s)

include hd he in
theorem projection_limit (z : H) :
    Tendsto (fun s ↦ projection j (W s) z) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x,hx⟩ := hd.exists_dist_lt z hε
  filter_upwards [eventually_ge_atTop ({x} : Finset F)] with s hs
  rw [dist_comm,Submodule.dist_starProjection_eq_infDist]
  exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem
    (show j (e x) ∈ (W s).map j.toLinearMap from ⟨_,he s _ (hs (Finset.mem_singleton_self x)),rfl⟩)) hx

include hd he in
theorem jet_approximation (hs : Skew j D) (hw : ∀ s, Preserves D (W s))
    {u : List ι → H} (hu : u ∈ domain j D) : u ∈ closure (Set.range (jet j D)) := by
  have h : Tendsto (fun s w ↦ projection j (W s) (u w)) atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr fun w ↦ projection_limit j e hd W he (u w)
  apply mem_closure_of_tendsto h
  filter_upwards with s
  obtain ⟨x,_,hx⟩ := projection_jet j D (W s) hs (hw s) hu
  exact ⟨x,(funext hx).symm⟩

theorem jet_closure (hs : Skew j D) (F : Type) (e : F → E) (hd : DenseRange (j ∘ e))
    (h : ∀ s : Finset F, ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ Preserves D W ∧
      ∀ x ∈ s, e x ∈ W) : closure (Set.range (jet j D)) = domain j D := by
  choose W hf hw he using h
  apply Set.Subset.antisymm
  · apply closure_minimal _ (closed j D)
    rintro _ ⟨x,rfl⟩
    exact jet_mem j D hs x
  exact fun _ hu ↦ jet_approximation j D e hd W he hs hw hu

end BMSZ.Howe.CompactJet
