import CombUnipotent.Theory.GoodIntegralFiniteRows

/-! # Uniformly over a compact target the truncated coefficient tends to its full value -/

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

variable (M : LiftPlan) {xs : DualPart} {n : ℕ} (p : Paint (n :: xs))
  (f : (M.obj p.tail).G → ℂ) (y v : Model (M.next p).l)

theorem tendsto_exp {d : ℝ} (hd : 0 < d) (B : ℝ) :
    Tendsto (fun r ↦ Real.exp (-d * r) * B) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hd tendsto_id)
  simpa only [Function.comp_def,id,neg_mul,zero_mul] using he.mul_const B

theorem coefficient_continuous {A : Stage} {X : Smooth A} (b : Witness X) (x u : X.E) :
    Continuous (fun h ↦ coefficient b h x u) :=
  b.form.continuous.comp (continuous_const.prodMk (X.strong u))

theorem compact_limit (x u : (M.rep p.tail).E)
    {K : Set (M.obj p).G} (hk : IsCompact K) :
    TendstoUniformlyOn
      (finiteRow M p (fun g ↦ coefficient (chain M p.tail) g x u) y v)
      (fun h ↦ coefficient (chain M p) h (vector (M.next p) x y) (vector (M.next p) u v))
      atTop K := by
  obtain ⟨I⟩ := integral M p
  have hd := Kind.delta_pos (M.obj p).sig.kind
  obtain ⟨B,hB⟩ :=
    tails I (GoodAbsolute.below (M.next p).descent (half_lt_self hd))
      (half_pos hd).le x u y v hk
  have he := tendsto_exp (mul_pos (M.obj p.tail).sig.kind.alpha_pos (half_pos hd)) B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with r hr
  intro h hh
  rw [dist_eq_norm,(formula M p h x u y v).2,finiteRow,← mul_sub,norm_mul,
    (M.next p).after.unit,one_mul]
  exact (hB h hh r).trans_lt hr

end BMSZ.Theory.GoodIntegral
