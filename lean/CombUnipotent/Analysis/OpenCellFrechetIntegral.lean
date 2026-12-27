import CombUnipotent.Analysis.OpenCellFrechetNet

/-!
# Integration in complete spaces defined by continuous seminorms

No norm is required on the target. The approximating net is Cauchy
for the original uniformity of the vector space.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory Filter
open scoped Topology Classical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module ℂ E] {f : X → E} {y z : E}

section
variable [TopologicalSpace E]

/-- A vector which integrates all continuous complex linear forms. -/
def Represents (μ : Measure X) (f : X → E) (y : E) : Prop :=
  ∀ L : E →L[ℂ] ℂ, Integrable (fun x ↦ L (f x)) μ ∧ L y = ∫ x, L (f x) ∂μ

variable [PolynormableSpace ℂ E]

theorem Represents.bound (h : Represents μ f y) (hi : SummableIn μ f)
    {p : Seminorm ℂ E} (hp : Continuous p) : p y ≤ ∫ x, p (f x) ∂μ := by
  obtain ⟨L,hL,he⟩ := norming hp y
  rw [← he,(h L).2]
  exact norm_integral_le_of_norm_le (hi.bound p hp) (Eventually.of_forall fun _ ↦ hL _)

theorem Represents.unique [T2Space E] (hy : Represents μ f y) (hz : Represents μ f z) :
    y = z := by
  by_contra h
  obtain ⟨p,hp⟩ := (PolynormableSpace.withSeminorms ℂ E).separating_of_T1
    (y - z) (sub_ne_zero.mpr h)
  obtain ⟨L,_,he⟩ := norming p.prop (y - z)
  apply hp
  rw [← he,map_sub,(hy L).2,(hz L).2,sub_self,norm_zero]

end

variable [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [CompleteSpace E] [SigmaFinite μ]

/-- Convergence of actual finite sums, with the required dual identities. -/
theorem SummableIn.converges (h : SummableIn μ f) :
    ∃ (s : Index E → SimpleFunc X E) (y : E),
      Tendsto (fun i ↦ finiteSum μ (s i)) atTop (𝓝 y) ∧ Represents μ f y := by
  obtain ⟨s,hs⟩ := h.net
  let T := fun i ↦ finiteSum μ (s i)
  have hc : Cauchy (Filter.map T atTop) := by
    refine cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro S hS
    rw [uniformity_eq_comap_nhds_zero_swapped] at hS
    obtain ⟨p,hp,ht⟩ := ((PolynormableSpace.hasBasis_zero_ball ℂ E).comap
      (fun q : E × E ↦ q.1 - q.2)).mem_iff.mp hS
    let D := {w : E | ∀ L : E →L[ℂ] ℂ, (∀ v, ‖L v‖ ≤ p v) →
      ‖L w - ∫ x, L (f x) ∂μ‖ < 1 / 2}
    refine ⟨D,show T ⁻¹' D ∈ atTop from hs p hp _ (by norm_num : 0 < (1 / 2 : ℝ)),?_⟩
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    apply ht
    apply (p.mem_ball_zero).mpr
    obtain ⟨L,hL,he⟩ := norming hp (y-z)
    change p (y-z) < 1
    rw [← he,map_sub]
    let a := ∫ x, L (f x) ∂μ
    rw [show L y - L z = (L y - a) - (L z - a) by abel]
    apply (norm_sub_le _ _).trans_lt
    exact (add_lt_add (hy L hL) (hz L hL)).trans_le (by norm_num)
  obtain ⟨y,hy⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨s,y,hy,fun L ↦ ⟨h.scalar L,?_⟩⟩
  apply tendsto_nhds_unique ((L.continuous.tendsto _).comp hy)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs (testNorm L) (testNorm_continuous L) ε hε] with i hi
  rw [dist_eq_norm]
  exact hi L (fun _ ↦ le_rfl)

/-- The integral, defined by completeness even on non-normable spaces. -/
def SummableIn.integral (h : SummableIn μ f) : E := h.converges.choose_spec.choose

theorem SummableIn.represents (h : SummableIn μ f) : Represents μ f h.integral :=
  h.converges.choose_spec.choose_spec.2

theorem SummableIn.integral_le (h : SummableIn μ f) {p : Seminorm ℂ E} (hp : Continuous p) :
    p h.integral ≤ ∫ x, p (f x) ∂μ := h.represents.bound h hp

end BMSZ.Analysis.OpenCell.Frechet
