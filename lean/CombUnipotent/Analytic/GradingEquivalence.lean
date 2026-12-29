import CombUnipotent.Analytic.GradedImages

/-! # The principal generators and dimensions of infinitesimal centralizers -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem weight_image_eq {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M) (h : L) :
    A '' weights h = weights (A h) := by
  apply Set.ext
  intro w
  constructor
  · rintro ⟨v, ⟨a, ha⟩, rfl⟩
    refine ⟨a, ?_⟩
    rw [← A.map_lie, ha, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := A.surjective w
    obtain ⟨a, ha⟩ := hw
    refine ⟨v, ⟨a, ?_⟩, rfl⟩
    apply A.injective
    change A ⁅h, v⁆ = A (a • v)
    rw [A.map_lie, map_smul]
    exact ha

theorem map_generators {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    (ha : Function.Surjective A) {p : L} (hp : PrincipalGenerators p) :
    PrincipalGenerators (A p) := by
  unfold PrincipalGenerators at hp ⊢
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨x, rfl⟩ := ha y
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L
      {v | ⁅p, v⁆ = 0 ∨ ⁅p, v⁆ = (2 : ℂ) • v ∨ ⁅p, v⁆ = (-2 : ℂ) • v} := by
    rw [hp]
    exact LieSubalgebra.mem_top x
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    apply LieSubalgebra.subset_lieSpan
    change ⁅A p, A x⁆ = 0 ∨ ⁅A p, A x⁆ = (2 : ℂ) • A x ∨
      ⁅A p, A x⁆ = (-2 : ℂ) • A x
    rw [← LieHom.map_lie A p x]
    rcases hx with hx | hx | hx
    · exact Or.inl (by rw [hx, map_zero])
    · exact Or.inr (Or.inl (by rw [hx, map_smul]))
    · exact Or.inr (Or.inr (by rw [hx, map_smul]))
  | zero =>
    rw [map_zero]
    exact LieSubalgebra.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact LieSubalgebra.add_mem _ ihx ihy
  | smul a x _ ih =>
    rw [map_smul]
    exact LieSubalgebra.smul_mem _ a ih
  | lie x y _ _ ihx ihy =>
    rw [LieHom.map_lie A x y]
    exact LieSubalgebra.lie_mem _ ihx ihy

theorem fix_equiv_dim {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M) (x : L) :
    finrank ℂ (lieFix (A x)) = finrank ℂ (lieFix x) := by
  let e := A.toLinearEquiv
  have h : Submodule.map e.toLinearMap (lieFix x) = lieFix (A x) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ⁅x, z⁆ = 0 at hz
      change ⁅A x, A z⁆ = 0
      rw [← A.map_lie, hz, map_zero]
    · intro hy
      obtain ⟨z, rfl⟩ := A.surjective y
      refine ⟨z, ?_, rfl⟩
      change ⁅A x, A z⁆ = 0 at hy
      change ⁅x, z⁆ = 0
      apply A.injective
      change A ⁅x, z⁆ = A 0
      rw [A.map_lie, map_zero]
      exact hy
  rw [← h]
  exact (e.submoduleMap (lieFix x)).finrank_eq.symm

theorem triple_fix_stable {L : Type*} [ComplexLie L] {h e f : L} (t : Triple h e f) {v : L}
    (hv : v ∈ lieFix e) :
    ⁅h, v⁆ ∈ lieFix e := by
  change ⁅e, v⁆ = 0 at hv
  change ⁅e, ⁅h, v⁆⁆ = 0
  rcases t with t | ⟨rfl, rfl, rfl⟩
  · have heh : ⁅e, h⁆ = -⁅h, e⁆ := (lie_skew e h).symm
    rw [leibniz_lie, heh, t.lie_h_e_nsmul, two_nsmul, neg_lie, add_lie, hv]
    simp
  · simp

end BMSZ.Counting.Analytic
