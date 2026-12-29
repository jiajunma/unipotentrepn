import CombUnipotent.Howe.HilbertOrbit

/-!
# Joint continuity of the extended translations

Approximate the Hilbert vector at the point in question, then
use the same approximant for all nearby group elements and vectors.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace

variable {G E Q : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

variable {π : G →* (E →L[ℂ] E)} {j : E →L[ℂ] Q} {U : G →* (Q →L[ℂ] Q)}
  (hd : DenseRange j) (hu : Extends π j U) (hπ : ∀ x, Continuous fun g ↦ π g x)
  (r : Scale.Controlled π) (hr : r.p = normA j)

include hd hu hr in
theorem Extends.lipschitz (g : G) (x y : Q) :
    dist (U g x) (U g y) ≤ r.cost g * dist x y := by
  rw [dist_eq_norm_sub,← map_sub,dist_eq_norm_sub]
  exact Extends.bound hd hu g (fun z ↦ by
    have h := r.bound g z
    rw [hr] at h
    exact h) _

include hd hu hπ hr in
theorem Extends.joint : Continuous (fun u : G × Q ↦ U u.1 u.2) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := r.pos u.1
  obtain ⟨x,hx⟩ := hd.exists_dist_lt u.2 (show 0 < ε / (2 * r.cost u.1) by positivity)
  let b (v : G × Q) := r.cost v.1 * dist v.2 (j x) +
    dist (j (π v.1 x)) (j (π u.1 x)) + r.cost u.1 * dist u.2 (j x)
  have hb : Continuous b :=
    ((r.continuous.comp continuous_fst |>.mul (continuous_snd.dist continuous_const)).add
      ((j.continuous.comp ((hπ x).comp continuous_fst)).dist continuous_const)).add continuous_const
  have he : b u < ε := by
    dsimp [b]
    rw [dist_self,add_zero,← two_mul,← mul_assoc,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hx
  filter_upwards [hb.continuousAt.eventually (gt_mem_nhds he)] with v hv
  refine lt_of_le_of_lt ?_ hv
  refine (dist_triangle4 (U v.1 v.2) (U v.1 (j x)) (U u.1 (j x)) (U u.1 u.2)).trans ?_
  rw [dist_comm (U u.1 (j x)) (U u.1 u.2)]
  exact add_le_add (add_le_add (Extends.lipschitz hd hu r hr v.1 _ _)
    (by rw [hu v.1 x,hu u.1 x])) (Extends.lipschitz hd hu r hr u.1 _ _)

end BMSZ.Howe.HilbertOrbit
