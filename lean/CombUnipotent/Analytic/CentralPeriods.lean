import CombUnipotent.Analytic.CentralQuotient

/-! # Local periods, their cosets and the adjoint spectrum -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_exp_fiber {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (x y : L) :
    quotientExp D N x = quotientExp D N y ↔ D.exp x * (D.exp y)⁻¹ ∈ N := by
  change (↑(D.exp x) : G ⧸ N) = (↑(D.exp y) : G ⧸ N) ↔ D.exp x * (D.exp y)⁻¹ ∈ N
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

theorem quotient_regular_kernel {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    {x : L} (hx : D.exp x ∈ N) (hn : N ≤ Subgroup.center G) {v : L} (hv : v ≠ 0) {a : ℂ}
    (ha : ⁅x, v⁆ = a • v) :
    ∃ n : ℤ, a = n * (2 * π * Complex.I) := by
  apply Complex.exp_eq_one_iff.mp
  apply smul_left_injective ℂ hv
  have h := adjoint_weight D x v a 1 ha
  rw [one_smul, one_mul, adjoint_center D (hn hx)] at h
  simpa using h.symm

theorem period_transitive {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (N : Subgroup G) {p x y : L}
    (hx : periodDefect D p x ∈ N) (hy : periodDefect D p y ∈ N) :
    D.exp ((2 * π * Complex.I : ℂ) • x) * (D.exp ((2 * π * Complex.I : ℂ) • y))⁻¹ ∈ N := by
  simpa [periodDefect, mul_assoc] using N.mul_mem hx (N.inv_mem hy)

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
