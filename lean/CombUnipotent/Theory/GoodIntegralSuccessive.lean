import CombUnipotent.Theory.GoodIntegralProcess

/-! # Convergence of the successive compact integrations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

variable {xs : DualPart} {n : ℕ}

variable {M : LiftPlan} {p : Paint xs} {x u : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ}

theorem Process.limit (h : Process M p x u F) {K : Set (M.obj p).G} (hk : IsCompact K) :
    TendstoUniformlyOn F (fun g ↦ coefficient (chain M p) g x u) (stages xs) K := by
  induction h with
  | initial q x u =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun rs g _ ↦ by rw [scalar,dist_self]; exact hε)
  | @next ys m q x u y v F h ih =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh := half_pos hε
    apply (next_stage _).mpr
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (compact_limit M q y v x u hk)) _ hh] with r hr
    obtain ⟨δ,hd,hL⟩ := allowance (L := propagation M q y v r) hh
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (ih (compact_ball _ r))) _ hd] with rs hs
    intro g hg
    have hk := stability M q (fun t ↦ coefficient (chain M q.tail) t x u) y v (F rs) r
      (coefficient_continuous _ x u) (h.continuous rs)
      (fun t ht ↦ by rw [← dist_eq_norm]; exact (hs t ht).le) g
    rw [finiteNext]
    rw [← dist_eq_norm] at hk
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hr g hg)
      (hk.trans_lt hL)).trans_eq (add_halves ε))

end BMSZ.Theory.GoodIntegral
