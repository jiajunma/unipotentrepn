import CombUnipotent.Theory.WavefrontColumnLocal
import CombUnipotent.Theory.ParabolicTraceSupport

/-! # An order-zero estimate for the parabolic pullback on every compact window -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Chart
variable (c : Chart p) [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
include c

theorem window {S : Set G} (hS : IsCompact S) :
    ∃ (L : Set M) (C : ℝ), IsCompact L ∧ 0 ≤ C ∧
      ∀ (f : p.target.test) (B : ℝ), 0 ≤ B → Function.support f.val ⊆ S →
      (∀ x, ‖f.val x‖ ≤ B) → Function.support (p.constantTerm f).val ⊆ L ∧
        ∀ l, ‖(p.constantTerm f).val l‖ ≤ B * C := by
  let _ := c.compact
  let _ := c.toMeasures.haarN
  let _ := c.toMeasures.haarK
  obtain ⟨L,N,hL,hN,h⟩ := c.support hS
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn (c.weight).continuousOn
  let a : p.N → ℝ := N.indicator (fun _ ↦ 1)
  have ha : Integrable a c.dn := by
    rw [integrable_indicator_iff hN.measurableSet]
    exact integrableOn_const hN.measure_lt_top.ne
  let m := ∫ _ : p.K, ∫ n, a n ∂c.dn ∂c.dk
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  refine ⟨L,|C| * m,hL,mul_nonneg (abs_nonneg _) hm,fun f B hB hs hb ↦ ?_⟩
  have outside (l) (hl : l ∉ L) : (p.constantTerm f).val l = 0 := by
    have e (k : p.K) (n : p.N) : test p f.val l k n = 0 := by
      by_contra ne
      exact hl (h k k l n (hs ne)).1
    simp only [c.toMeasures.constant,e,integral_zero,mul_zero]
  refine ⟨fun l hn ↦ by by_contra hl; exact hn (outside l hl),fun l ↦ ?_⟩
  by_cases hl : l ∈ L
  · have bound (k : p.K) : ‖∫ n, test p f.val l k n ∂c.dn‖ ≤ B * ∫ n, a n ∂c.dn := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (ha.const_mul B)
      exact Eventually.of_forall fun n ↦ by
        by_cases hn : n ∈ N
        · rw [show a n = 1 from Set.indicator_of_mem hn _,mul_one]
          exact hb _
        have hz : test p f.val l k n = 0 := by
          by_contra ne
          exact hn (h k k l n (hs ne)).2
        rw [hz,norm_zero,show a n = 0 from Set.indicator_of_notMem hn _,mul_zero]
    have ht : ‖∫ k, ∫ n, test p f.val l k n ∂c.dn ∂c.dk‖ ≤ B * m := by
      unfold m
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall bound)
    rw [c.toMeasures.constant,norm_mul]
    apply (mul_le_mul ((hC _ hl).trans (le_abs_self _)) ht (norm_nonneg _) (abs_nonneg C)).trans
    exact le_of_eq (by ring)
  rw [outside l hl,norm_zero]
  exact mul_nonneg hB (mul_nonneg (abs_nonneg _) hm)

theorem order_zero {T : p.source.test →ₗ[ℂ] ℂ} (hT : Column.OrderZero T) :
    Column.OrderZero (T.comp (p.constantTerm)) := by
  intro S hS
  obtain ⟨L,M,hL,hM,h⟩ := c.window hS
  obtain ⟨C,hC,he⟩ := hT L hL
  refine ⟨M*C,mul_nonneg hM hC,fun f B hB hs hb ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := h f B hB hs hb
  rw [← mul_assoc]
  exact he _ _ (mul_nonneg hB hM) h₁ h₂

end Chart

end BMSZ.Theory.CharacterSpace.Parabolic
