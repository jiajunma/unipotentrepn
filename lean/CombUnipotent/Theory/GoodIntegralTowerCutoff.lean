import CombUnipotent.Theory.GoodIntegralTowerGlobal

/-! # Simultaneous convergence of the compact integrations on the whole group -/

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

theorem cutoff (h : Process M p x u F) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ rs : List ℝ, rs.length = xs.length → (∀ s ∈ rs, R ≤ s) →
      ∀ g, ‖coefficient (chain M p) g x u - F rs g‖ < ε := by
  obtain ⟨L,hL⟩ := joint_exists h
  obtain ⟨θ,hθ,hd⟩ := available (M.obj p) xs.length
  obtain ⟨B,hB⟩ := hL.global_error hθ.le hd
  have t := tendsto_exp (mul_pos (Kind.alpha_pos (M.obj p).sig.kind) hθ) B
  obtain ⟨R,hR,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (t.eventually (gt_mem_nhds hε))).exists
  refine ⟨R,hR,fun rs hn hs g ↦ ?_⟩
  rw [← hL.rectangle g rs hn]
  exact (hB g R _ (L.space.measurable_window rs) (fun a ha ↦
    le_of_not_gt fun ht ↦ ha (L.space.contains hn hs a ht))).trans_lt hb

theorem uniform (h : Process M p x u F)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {s : ι → List ℝ}
    (hr : Tendsto r l atTop)
    (hs : ∀ᶠ i in l, (s i).length = xs.length ∧ ∀ t ∈ s i, r i ≤ t) :
    TendstoUniformly (fun i g ↦ F (s i) g)
      (fun g ↦ coefficient (chain M p) g x u) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨R,_,hR⟩ := cutoff h hε
  filter_upwards [hs,hr.eventually (eventually_ge_atTop R)] with i hi hi'
  intro g
  rw [dist_eq_norm]
  exact hR (s i) hi.1 (fun t ht ↦ hi'.trans (hi.2 t ht)) g

end BMSZ.Theory.GoodIntegral.TowerBounds
