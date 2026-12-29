import CombUnipotent.Analytic.CentralQuotient

/-! # Local periods, their cosets and the adjoint spectrum -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem period_fiber_coset {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (p : L) :
    {x : L | periodDefect D p x ∈ N} = {x : L | ∃ n ∈ N, D.exp ((2 * π * Complex.I : ℂ) • x) = n * neutralExp D p} := by
  ext x
  simp only [Set.mem_setOf_eq, periodDefect]
  constructor
  · intro hx
    exact ⟨_, hx, by simp⟩
  · rintro ⟨n, hn, h⟩
    rw [h, mul_inv_cancel_right]
    exact hn

theorem quotient_same_periods {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    {P : Subgroup G} [P.Normal] (hn : N ≤ P) {x y : L} (he : quotientExp D N x = quotientExp D N y) :
    quotientExp D P x = quotientExp D P y := by
  exact (QuotientGroup.eq_iff_div_mem (N := P) (x := D.exp x) (y := D.exp y)).2
    (hn ((QuotientGroup.eq_iff_div_mem (N := N) (x := D.exp x) (y := D.exp y)).1 he))

end BMSZ.Counting.Analytic
