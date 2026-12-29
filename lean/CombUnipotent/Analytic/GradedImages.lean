import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios

/-! # Semisimplicity, positive weights and central squares under comparison -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem map_semisimple {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    (ha : Function.Surjective A) {x : L} (hx : SemisimpleElement x) :
    SemisimpleElement (A x) := by
  unfold SemisimpleElement at hx ⊢
  apply eq_top_iff.mpr
  intro v hv
  clear hv
  obtain ⟨y, rfl⟩ := ha v
  have hy : y ∈ Submodule.span ℂ (weights x) := by
    rw [hx]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    apply Submodule.subset_span
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, by rw [← LieHom.map_lie A, ha, map_smul]⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add z w _ _ hz hw =>
    rw [map_add]
    exact Submodule.add_mem _ hz hw
  | smul a z _ hz =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hz

theorem positive_image_eq {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M)
    (h : L) :
    A '' positive h = positive (A h) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, ⟨j, hj, hv⟩, rfl⟩
    exact ⟨j, hj, by rw [← A.map_lie, hv, map_smul]⟩
  · rintro w ⟨j, hj, hw⟩
    obtain ⟨v, rfl⟩ := A.surjective w
    refine ⟨v, ⟨j, hj, ?_⟩, rfl⟩
    apply A.injective
    change A ⁅h, v⁆ = A ((j : ℂ) • v)
    rw [A.map_lie, map_smul]
    exact hw

theorem neutral_defect_image {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p h : L) :
    φ (neutralDefect D p h) = neutralDefect E (A p) (A h) := by
  unfold neutralDefect neutralExp
  rw [map_mul, map_inv, hc, hc, map_smul, map_smul]

theorem defect_square_central {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {p h e f : L} (hp : PrincipalGenerators p) (t : Triple h e f) :
    neutralDefect D p h ^ 2 ∈ Subgroup.center G := by
  have hi : (neutralExp D p)⁻¹ ∈ Subgroup.center G :=
    (Subgroup.center G).inv_mem (principal_central D hp)
  have hc : Commute (neutralExp D h) (neutralExp D p)⁻¹ :=
    Subgroup.mem_center_iff.mp hi (neutralExp D h)
  unfold neutralDefect
  rw [hc.mul_pow]
  exact (Subgroup.center G).mul_mem (neutral_square_central D t)
    ((Subgroup.center G).pow_mem hi 2)

end BMSZ.Counting.Analytic
