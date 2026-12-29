import CombUnipotent.Analysis.NativeRallisReductiveRescaled
import CombUnipotent.Howe.PolynomialBound

/-! # From the fixed-scale inequality to a polynomial bound -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open scoped Classical SchwartzMap

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F] [CompleteSpace F]
  {σ : G →* (F →L[ℂ] F)}

attribute [local instance] countable right inv

omit [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F] [CompleteSpace F] in
theorem fixed_bound (u : Axes G) (a : CW d π)
    {D : Fin u.n → E →L[ℂ] E} (h : ∀ j, Generates π (u.d j) (D j))
    (T : E →L[ℂ] F) (hi : Function.Injective T) (he : ∀ g x, T (π g x) = σ g (T x))
    (p : BMSZ.Howe.Scale.Controlled σ) (hp : ∀ x, p.p x = 0 → x = 0)
    (q : BMSZ.Howe.Scale.Controlled π) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (∀ j, q.p (D j x) ≤ R * q.p x) → q.p x ≤ C * p.p (T x) := by
  let W := {x | ∀ j, q.p (D j x) ≤ R * q.p x}
  refine cone_bound (i := K.subtype) (dk K) (p.pull T he) q
    (fun x ex ↦ hi ((hp _ ex).trans (map_zero T).symm))
    continuous_subtypeVal (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv)
    a.admissible W ?_ ?_
  · intro c x hx j
    rw [map_smul, map_smul_eq_mul, map_smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
  intro ε hε
  obtain ⟨C, _, hC⟩ := word_bound q u.d u.dir D h
  have ht : Tendsto (fun k : K ↦ (k.val)⁻¹) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun k : K ↦ (k.val)⁻¹) := continuous_subtypeVal.inv
    simpa using hc.tendsto 1
  have hv := u.at_one.comp ht
  have ht' : Tendsto (fun k : K ↦ C * R * ‖u.read (k.val)⁻¹‖) (𝓝 1) (𝓝 0) := by
    simpa using hv.norm.const_mul (C * R)
  filter_upwards [ht.eventually u.inverse, hv.eventually (Metric.closedBall_mem_nhds 0 one_pos),
    ht'.eventually (gt_mem_nhds hε)] with k hk hb he' x hx hx'
  change q.p (π (k.val)⁻¹ x - x) < ε
  rw [← hk]
  exact (hC x R hR (fun j ↦ by simpa only [hx', mul_one] using hx j) _
    (by simpa only [Function.comp_apply, Metric.mem_closedBall, dist_zero_right] using hb)).trans_lt he'

variable {D : Fin n → E →L[ℂ] E} [FiniteDimensional ℝ R]

theorem polynomial_bound (a : CW d π) (hs : ∀ y, Continuous fun g ↦ σ g y)
    (T : E →L[ℂ] F) (he : ∀ g x, T (π g x) = σ g (T x))
    (p : BMSZ.Howe.Scale.Controlled σ) (q : BMSZ.Howe.Scale.Controlled π)
    (hd : ∀ j, Generates π (M.chart.d j) (D j))
    (h : FixedBounds T p q D) : PowerBound T p q D := by
  have := Moment.separating (X := E)
  by_contra hn
  obtain ⟨u⟩ := h.failure hn
  obtain ⟨L,Λ,ξ,ε,hL,hM,hξ,hε,hout⟩ :=
    u.witness M.chart a.strong hs he hd
  have hr := (u.tends.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds
  obtain ⟨g,hg⟩ := scaled_trace_contract a a.strong q hd hr (.of_forall fun i ↦ (u.pos i).ne')
    u.norm hL hM hξ hε
  exact hout g hg

end BMSZ.Analysis.OpenCell.Reductive
