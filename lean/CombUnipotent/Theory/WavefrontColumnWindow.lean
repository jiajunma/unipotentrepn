import CombUnipotent.Theory.WavefrontColumnDelta

/-! # Uniform order-zero bounds for normalized constant terms -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (d : TraceTests u)

theorem term_window {S : Set U.G} (hS : IsCompact S) :
    ∃ (L : Set (Levi u)) (M : ℝ), IsCompact L ∧ 0 ≤ M ∧
      ∀ (f : d.target.test) (B : ℝ), 0 ≤ B → Function.support f.val ⊆ S →
      (∀ x, ‖f.val x‖ ≤ B) → Function.support (d.constant u f).val ⊆ L ∧
        ∀ l, ‖(d.constant u f).val l‖ ≤ B * M := by
  obtain ⟨L,N,hL,hN,h⟩ := support_window u hS
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn (weight_continuous u d).continuousOn
  let a : u.frame.native.par.N → ℝ := N.indicator (fun _ ↦ 1)
  have ha : Integrable a d.dn := by
    rw [integrable_indicator_iff hN.measurableSet]
    exact integrableOn_const hN.measure_lt_top.ne
  let m := ∫ _ : U.native.K, ∫ n, a n ∂d.dn ∂U.dk
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  refine ⟨L,|C| * m,hL,mul_nonneg (abs_nonneg _) hm,fun f B hB hs hb ↦ ?_⟩
  have outside (l) (hl : l ∉ L) : (d.constant u f).val l = 0 := by
    have e (k : U.native.K) (n : u.frame.native.par.N) : integrand u f.val l k n = 0 := by
      by_contra ne
      exact hl (h k l n (hs ne)).1
    change term u d.dn f.val l = _
    simp only [term,e,integral_zero,mul_zero]
  refine ⟨fun l hn ↦ by by_contra hl; exact hn (outside l hl),fun l ↦ ?_⟩
  by_cases hl : l ∈ L
  · have bound (k : U.native.K) : ‖∫ n, integrand u f.val l k n ∂d.dn‖ ≤ B * ∫ n, a n ∂d.dn := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (ha.const_mul B)
      exact Eventually.of_forall fun n ↦ by
        by_cases hn : n ∈ N
        · rw [show a n = 1 from Set.indicator_of_mem hn _,mul_one]
          exact hb _
        have hz : integrand u f.val l k n = 0 := by
          by_contra ne
          exact hn (h k l n (hs ne)).2
        rw [hz,norm_zero,show a n = 0 from Set.indicator_of_notMem hn _,mul_zero]
    have ht : ‖∫ k, ∫ n, integrand u f.val l k n ∂d.dn ∂U.dk‖ ≤ B * m := by
      unfold m
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall bound)
    change ‖term u d.dn f.val l‖ ≤ _
    rw [term,norm_mul]
    apply (mul_le_mul ((hC _ hl).trans (le_abs_self _)) ht (norm_nonneg _) (abs_nonneg C)).trans
    exact le_of_eq (by ring)
  rw [outside l hl,norm_zero]
  exact mul_nonneg hB (mul_nonneg (abs_nonneg _) hm)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
