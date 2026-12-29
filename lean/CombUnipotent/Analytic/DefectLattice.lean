import CombUnipotent.Analytic.ObstructionGroup
import CombUnipotent.Analytic.CentralPeriods

/-! # The least kernel and integral weights in a central quotient -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem defect_le_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (N : Subgroup G) (p h : L) :
    defectGroup D p h ≤ N ↔ killsDefect D N p h := by
  unfold defectGroup killsDefect
  rw [Subgroup.closure_le, Set.singleton_subset_iff]
  exact Iff.rfl

theorem defect_normal {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p h : L) (hz : neutralExp D h ∈ Subgroup.center G)
    (hu : neutralExp D p ∈ Subgroup.center G) :
    (defectGroup D p h).Normal := by
  apply Subgroup.normal_of_le_center
  rw [defectGroup, Subgroup.closure_le]
  rintro x hx
  rw [Set.mem_singleton_iff.mp hx, neutralDefect]
  exact (Subgroup.center G).mul_mem hz ((Subgroup.center G).inv_mem hu)

theorem defect_inverse_group {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p h : L) :
    defectGroup D p h = defectGroup D h p := by
  have aux (a b : G) (hab : b⁻¹ = a) :
      Subgroup.closure {a} ≤ Subgroup.closure {b} := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    have hb : b ∈ Subgroup.closure ({b} : Set G) :=
      Subgroup.subset_closure (Set.mem_singleton _)
    have ha := (Subgroup.closure ({b} : Set G)).inv_mem hb
    rw [hab] at ha
    exact ha
  unfold defectGroup
  apply le_antisymm
  · apply aux
    simp only [neutralDefect, mul_inv_rev, inv_inv]
  · apply aux
    simp only [neutralDefect, mul_inv_rev, inv_inv]

theorem defect_group_triangle {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p h z : L) :
    defectGroup D p z ≤ defectGroup D h z ⊔ defectGroup D p h := by
  apply (Subgroup.closure_le _).2
  apply Set.singleton_subset_iff.mpr
  have hx : neutralDefect D h z ∈ defectGroup D h z :=
    Subgroup.subset_closure (Set.mem_singleton _)
  have hy : neutralDefect D p h ∈ defectGroup D p h :=
    Subgroup.subset_closure (Set.mem_singleton _)
  have he : neutralDefect D p z = neutralDefect D h z * neutralDefect D p h := by
    unfold neutralDefect
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [he]
  exact Subgroup.mul_mem _
    ((show defectGroup D h z ≤ defectGroup D h z ⊔ defectGroup D p h from le_sup_left) hx)
    ((show defectGroup D p h ≤ defectGroup D h z ⊔ defectGroup D p h from le_sup_right) hy)

theorem period_integral_quotient {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) {p x : L} (hp : PrincipalGenerators p)
    (hx : periodDefect D p x ∈ N) {v : L} (hv : v ≠ 0) {a : ℂ} (ha : ⁅x, v⁆ = a • v) :
    ∃ n : ℤ, a = (n : ℂ) := by
  have h := adjoint_center D (hN hx)
  rw [periodDefect, map_mul, map_inv, principal_fixed D hp, inv_one, mul_one] at h
  have he : Complex.exp ((2 * π * Complex.I : ℂ) * a) = 1 := by
    apply smul_left_injective ℂ hv
    change Complex.exp ((2 * π * Complex.I : ℂ) * a) • v = (1 : ℂ) • v
    rw [← adjoint_weight D x v a _ ha, h, one_smul]
    <;> rfl
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨n, ?_⟩
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  rw [hn]
  <;> ring

end BMSZ.Counting.Analytic
