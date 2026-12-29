import CombUnipotent.Howe.CompactJetApproximation

/-!
# Closed range of the compact jet map

Complete seminormed data can be tested on finitely many coordinates
of jets. The order of composition of words is reversed when recording
the most recent derivative at the head of the list.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta

variable {E H ι : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (j : E →L[ℂ] H) (D : ι → E →L[ℂ] E)

theorem op_reverse (w : List ι) (i : ι) (x : E) :
    op D (w ++ [i]) x = op D w (D i x) := by
  induction w with
  | nil => rfl
  | cons k w ih => exact congrArg (D k) ih

variable [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  (h : ∀ p : Seminorm ℂ E, Continuous p →
    Sobolev.Dominated (fun T ↦ T ∈ Set.range (op D)) (fun x ↦ ‖j x‖) p)

include h

theorem jet_inducing : Topology.IsInducing (jet j D) := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr (le_antisymm ?_ ?_)
  · apply tendsto_iff_comap.mp
    simpa only [map_zero] using (jet j D).continuous.tendsto 0
  intro U hU
  obtain ⟨p,hp,e⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hU
  obtain ⟨s,C,hC,hw,he⟩ := h p hp
  let r : ℝ := 1/(C+1)
  have hr : 0 < r := by unfold r;positivity
  have hcr : C*r < 1 := by
    unfold r
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  let l := comap (jet j D) (𝓝 0)
  have ht : Tendsto (jet j D) l (𝓝 0) := tendsto_comap
  have hv : ∀ᶠ x in l, ∀ T ∈ s, ‖j (T x)‖ < r := by
    apply (eventually_all_finset s).mpr
    intro T hT
    obtain ⟨w,rfl⟩ := hw T hT
    have hm : Tendsto (fun x ↦ jet j D x w) l (𝓝 0) :=
      (tendsto_pi_nhds.mp ht) w
    change ∀ᶠ x in l, ‖jet j D x w‖ < r
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hm r hr
  exact hv.mono fun x hx ↦ e (p.mem_ball_zero.mpr
    ((he x r hr.le fun T hT ↦ (hx T hT).le).trans_lt hcr))

theorem jet_closed [CompleteSpace E] : IsClosed (Set.range (jet j D)) :=
  (AddMonoidHom.isUniformInducing_of_isInducing (jet_inducing j D h)).isComplete_range.isClosed

end BMSZ.Howe.CompactJet
