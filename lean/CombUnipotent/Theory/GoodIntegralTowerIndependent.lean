import CombUnipotent.Theory.GoodIntegralTowerGap

/-! # Independent limits for the compact integrations at all levels -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite
variable {M : LiftPlan} {xs : DualPart} {p : Paint xs} {x u : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ} {L : Kernel (M.obj p) xs.length}

theorem uniform_error (h : Process M p x u F) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : xs.length * θ < (M.obj p).sig.kind.delta)
    {D : Set (M.obj p).G} (hk : IsCompact D) :
    ∃ B : ℝ, ∀ g ∈ D, ∀ (r : ℝ) (rs : List ℝ),
      rs.length = xs.length → (∀ s ∈ rs, r ≤ s) →
      ‖coefficient (chain M p) g x u - F rs g‖ ≤
        Real.exp (-((M.obj p).sig.kind.alpha * θ) * r) * B := by
  obtain ⟨L,hL⟩ := joint_exists h
  obtain ⟨b,hb⟩ := hL.error hθ hd hk
  refine ⟨b,fun g hg r rs hn hrs ↦ ?_⟩
  rw [← hL.rectangle g rs hn]
  exact hb g hg r _ (L.space.measurable_window rs) fun a ha ↦
    le_of_not_gt fun ht ↦ ha (L.space.contains hn hrs a ht)

theorem available (S : Stage) (n : ℕ) : ∃ θ : ℝ, 0 < θ ∧ n * θ < S.sig.kind.delta := by
  have hd := Kind.delta_pos S.sig.kind
  have t : 0 < (n : ℝ) + 1 := by positivity
  let θ := S.sig.kind.delta / (n+1 : ℝ)
  have hp : 0 < θ := div_pos hd t
  have e : ((n : ℝ) + 1) * θ = S.sig.kind.delta := mul_div_cancel₀ _ t.ne'
  exact ⟨θ,hp,by nlinarith⟩

/-- All radii may be chosen independently. The result holds along
any filter for which their common lower bound tends to infinity. -/
theorem independent (h : Process M p x u F)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {s : ι → List ℝ}
    (hr : Tendsto r l atTop)
    (hs : ∀ᶠ i in l, (s i).length = xs.length ∧ ∀ t ∈ s i, r i ≤ t)
    {D : Set (M.obj p).G} (hk : IsCompact D) :
    TendstoUniformlyOn (fun i g ↦ F (s i) g)
      (fun g ↦ coefficient (chain M p) g x u) l D := by
  obtain ⟨θ,hθ,hd⟩ := available (M.obj p) xs.length
  obtain ⟨B,hB⟩ := uniform_error h hθ.le hd hk
  have lim := (tendsto_exp (mul_pos (Kind.alpha_pos (M.obj p).sig.kind) hθ) B).comp hr
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hs,lim.eventually (gt_mem_nhds hε)] with i hi hi'
  intro g hg
  rw [dist_eq_norm]
  exact (hB g hg (r i) (s i) hi.1 hi.2).trans_lt hi'

theorem diagonal (h : Process M p x u F) {D : Set (M.obj p).G} (hk : IsCompact D) :
    TendstoUniformlyOn (fun r g ↦ F (List.replicate xs.length r) g)
      (fun g ↦ coefficient (chain M p) g x u) atTop D := by
  refine independent h tendsto_id (Eventually.of_forall fun r ↦ ?_) hk
  exact ⟨List.length_replicate,fun t ht ↦ (List.eq_of_mem_replicate ht).ge⟩

end BMSZ.Theory.GoodIntegral.TowerBounds
