import CombUnipotent.Howe.BoundedVectors
import CombUnipotent.Howe.AxisEstimate
import CombUnipotent.Howe.OrbitNorm
import CombUnipotent.Analysis.NativeAdmissible

/-!
# The fixed-scale inequality for an injective morphism

A bound on finitely many generators gives uniform compact continuity
on the normalized cone. At any fixed scale this compares a controlled
seminorm on the domain with the norm pulled back along the morphism.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Filter Topology
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}

def Controlled.pull (p : Controlled σ) (T : E →L[ℂ] F)
    (he : ∀ g x, T (π g x) = σ g (T x)) : Controlled π where
  p := p.p.comp T.toLinearMap
  cont := p.cont.comp T.continuous
  cost := p.cost
  pos := p.pos
  continuous := p.continuous
  bound g x := by
    change p.p (T (π g x)) ≤ _
    rw [he]
    exact p.bound _ _

/-- Ordered coordinates at the identity, with a continuous local right inverse. -/
structure Axes (G : Type) [Group G] [TopologicalSpace G] where
  n : ℕ
  d : Fin n → ℝ → G
  dir : ∀ j, Direction (d j)
  read : G → Fin n → ℝ
  at_one : Tendsto read (𝓝 1) (𝓝 0)
  inverse : ∀ᶠ g in 𝓝 1, MatrixBox.word d (read g) = g

variable {A : ClassicalGroup} {δ : A.CoverData} {ρ : A.G →* (E →L[ℂ] E)}
  {τ : A.G →* (F →L[ℂ] F)}

theorem Axes.generators (u : Axes A.G) (a : SmoothModerate A ρ) :
    ∃ D : Fin u.n → E →L[ℂ] E, ∀ j, Generates ρ (u.d j) (D j) := by
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  exact Classical.axiomOfChoice fun j ↦ generator (π := ρ) (u.dir j)
    (fun x L ↦ (a.smooth _ (u.dir j) x L).of_le (by simp))

attribute [local instance] dk_compact dk_count dk_open dk_finite

theorem fixed_bound (u : Axes A.G) (a : CasselmanWallach δ ρ)
    {D : Fin u.n → E →L[ℂ] E} (h : ∀ j, Generates ρ (u.d j) (D j))
    (T : E →L[ℂ] F) (hi : Function.Injective T) (he : ∀ g x, T (ρ g x) = τ g (T x))
    (p : Controlled τ) (hp : ∀ x, p.p x = 0 → x = 0)
    (q : Controlled ρ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (∀ j, q.p (D j x) ≤ R * q.p x) → q.p x ≤ C * p.p (T x) := by
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  let W := {x | ∀ j, q.p (D j x) ≤ R * q.p x}
  refine cone_bound (i := A.native.K.subtype) A.dk (p.pull T he) q
    (fun x ex ↦ hi ((hp _ ex).trans (map_zero T).symm))
    continuous_subtypeVal (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv)
    a.admissible W ?_ ?_
  · intro c x hx j
    rw [map_smul, map_smul_eq_mul, map_smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
  intro ε hε
  obtain ⟨C, _, hC⟩ := word_bound q u.d u.dir D h
  have ht : Tendsto (fun k : A.native.K ↦ (k.val)⁻¹) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun k : A.native.K ↦ (k.val)⁻¹) := continuous_subtypeVal.inv
    simpa using hc.tendsto 1
  have hv := u.at_one.comp ht
  have ht' : Tendsto (fun k : A.native.K ↦ C * R * ‖u.read (k.val)⁻¹‖) (𝓝 1) (𝓝 0) := by
    simpa using hv.norm.const_mul (C * R)
  filter_upwards [ht.eventually u.inverse, hv.eventually (Metric.closedBall_mem_nhds 0 one_pos),
    ht'.eventually (gt_mem_nhds hε)] with k hk hb he' x hx hx'
  change q.p (ρ (k.val)⁻¹ x - x) < ε
  rw [← hk]
  exact (hC x R hR (fun j ↦ by simpa only [hx', mul_one] using hx j) _
    (by simpa only [Function.comp_apply, Metric.mem_closedBall, dist_zero_right] using hb)).trans_lt he'

end BMSZ.Howe.Scale
