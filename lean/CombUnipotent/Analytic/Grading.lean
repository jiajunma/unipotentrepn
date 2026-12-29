import CombUnipotent.Analytic.Transport

/-! # Centrality and the principal grading -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem kernel_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {g : G} (hg : D.adj g = 1) :
    g ∈ Subgroup.center G := by
  apply commutes_on_generators (Set.range D.exp) (exponential_generation D)
  rintro _ ⟨x, rfl⟩
  have hc := D.conjugate g x
  rw [hg] at hc
  change D.exp x = g * D.exp x * g⁻¹ at hc
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    congrArg (fun y => y * g) hc

theorem even_of_fixed {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {h : L} (ha : D.adj (neutralExp D h) = 1) :
    EvenWeights h := by
  apply (even_weight_vectors h).mpr
  intro v hv a he
  apply (exp_pi_I_iff a).mp
  apply smul_left_injective ℂ hv
  change Complex.exp (π * Complex.I * a) • v = (1 : ℂ) • v
  rw [← adjoint_weight D h v a (π * Complex.I) he, one_smul]
  change D.adj (neutralExp D h) v = v
  rw [ha]
  rfl

theorem fixed_of_even {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {h : L} (hs : SemisimpleElement h)
    (he : EvenWeights h) :
    D.adj (neutralExp D h) = 1 := by
  apply LinearEquiv.ext
  intro x
  change (D.adj (neutralExp D h)).toLinearMap x = x
  refine fixed_on_span (D.adj (neutralExp D h)).toLinearMap (weights h) hs ?_ x
  intro v hv
  obtain ⟨a, ha⟩ := hv
  by_cases hv : v = 0
  · subst v
    exact map_zero _
  · have heven := (even_weight_vectors h).mp he v hv a ha
    change D.adj (D.exp ((π * Complex.I : ℂ) • h)) v = v
    rw [adjoint_weight D h v a _ ha, (exp_pi_I_iff a).mpr heven, one_smul]

/-- A generating family of pairs of root spaces and their common Cartan suffices. -/
theorem principal_of_weights {L : Type*} [ComplexLie L] (H : LieSubalgebra ℂ L) (p : H)
    {ι : Type*} (χ : ι → H → ℂ) (hc : ∀ x : H, ⁅(p : L), (x : L)⁆ = 0) (hw : ∀ i, χ i p = 2)
    (gen : LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ {v | ∃ i, v ∈ LieModule.weightSpace L (χ i)} ∪ {v | ∃ i, v ∈ LieModule.weightSpace L (-(χ i))}) = ⊤) :
    PrincipalGenerators (p : L) := by
  refine principal_derived (p : L) (H : Set L)
    {v | ∃ i, v ∈ LieModule.weightSpace L (χ i)}
    {v | ∃ i, v ∈ LieModule.weightSpace L (-(χ i))}
    ?_ ?_ ?_ gen
  · intro x hx
    exact hc ⟨x, hx⟩
  · rintro v ⟨i, hv⟩
    have h := (LieModule.mem_weightSpace (χ i) v).mp hv p
    rw [hw i] at h
    exact h
  · rintro v ⟨i, hv⟩
    have h := (LieModule.mem_weightSpace (-(χ i)) v).mp hv p
    rw [Pi.neg_apply, hw i] at h
    exact h

theorem grading_aut {L : Type*} [ComplexLie L] (A : L ≃ₗ[ℂ] L)
    (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) {p : L} (hp : PrincipalGenerators p) :
    PrincipalGenerators (A p) := by
  unfold PrincipalGenerators at hp ⊢
  apply eq_top_iff.mpr
  intro y hy
  clear hy
  obtain ⟨x, rfl⟩ := A.surjective y
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L {v | ⁅p, v⁆ = 0 ∨
      ⁅p, v⁆ = (2 : ℂ) • v ∨ ⁅p, v⁆ = (-2 : ℂ) • v} := by
    rw [hp]
    trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    apply LieSubalgebra.subset_lieSpan
    change ⁅A p, A x⁆ = 0 ∨ ⁅A p, A x⁆ = (2 : ℂ) • A x ∨
      ⁅A p, A x⁆ = (-2 : ℂ) • A x
    rw [← ha]
    rcases hx with h | h | h
    · left
      rw [h, map_zero]
    · right
      left
      rw [h, map_smul]
    · right
      right
      rw [h, map_smul]
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | smul a x _ ih =>
    rw [map_smul]
    exact LieSubalgebra.smul_mem _ a ih
  | lie x y _ _ ihx ihy =>
    rw [ha]
    exact LieSubalgebra.lie_mem _ ihx ihy

end BMSZ.Counting.Analytic
