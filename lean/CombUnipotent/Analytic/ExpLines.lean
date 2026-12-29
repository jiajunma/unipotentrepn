import CombUnipotent.Analytic.Comparison

/-! # Uniqueness and generation for maps compatible with exponentials -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem exp_line_unique {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {x y : L}
    (he : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), D.exp (z • x) = D.exp (z • y)) :
    x = y := by
  obtain ⟨U, hU, hinj⟩ := D.chart
  have ht (w : L) : Tendsto (fun z : ℂ => z • w) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : L)) := by
    have hc : Continuous (fun z : ℂ => z • w) :=
      continuous_id.smul continuous_const
    simpa only [zero_smul] using
      (hc.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hx : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z • x ∈ U := ht x hU
  have hy : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z • y ∈ U := ht y hU
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z, hz, hzx, hzy, heq⟩ :=
    (hn.and (hx.and (hy.and (he.filter_mono nhdsWithin_le_nhds)))).exists
  exact smul_right_injective L hz (hinj hzx hzy heq)

theorem hom_ext_exp {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {H : Type*} [Group H] (φ ψ : G →* H) (he : ∀ x, φ (D.exp x) = ψ (D.exp x)) :
    φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense (exponential_generation D)
  rintro _ ⟨x, rfl⟩
  exact he x

theorem compatible_comp {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) {K : Type*} [Group K] [TopologicalSpace K] {N : Type*}
    [ComplexLie N] [FiniteDimensional ℂ N] (F : ExpData K N) (ψ : H →* K) (B : M →ₗ[ℂ] N)
    (hd : ExpCompatible E F ψ B) :
    ExpCompatible D F (ψ.comp φ) (B.comp A) := by
  intro x
  change ψ (φ (D.exp x)) = F.exp (B (A x))
  rw [hc x, hd (A x)]

theorem compatible_inverse {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (σ : G ≃* H) (A : L ≃ₗ[ℂ] M)
    (hc : ExpCompatible D E σ.toMonoidHom A.toLinearMap) :
    ExpCompatible E D σ.symm.toMonoidHom A.symm.toLinearMap := by
  intro y
  change σ.symm (E.exp y) = D.exp (A.symm y)
  apply σ.injective
  rw [σ.apply_symm_apply]
  simpa using (hc (A.symm y)).symm

theorem exp_kernel_criterion {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (x : L) :
    D.exp x ∈ φ.ker ↔ E.exp (A x) = 1 := by
  change φ (D.exp x) = 1 ↔ E.exp (A x) = 1
  rw [hc x]

theorem exp_range_image {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) :
    φ '' Set.range D.exp = E.exp '' Set.range A := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨A x, ⟨x, rfl⟩, (hc x).symm⟩
  · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
    exact ⟨D.exp x, ⟨x, rfl⟩, hc x⟩

theorem compatible_surjective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup H] [PreconnectedSpace H]
    (ha : Function.Surjective A) :
    Function.Surjective φ := by
  have h : Subgroup.closure (Set.range E.exp) ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := ha y
    exact ⟨D.exp x, hc x⟩
  rw [exponential_generation E] at h
  intro y
  exact h (Subgroup.mem_top y)

theorem compatible_zero {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G] :
    A = 0 → φ = 1 := by
  intro hA
  refine MonoidHom.eq_of_eqOn_dense (exponential_generation D) ?_
  rintro y ⟨x, rfl⟩
  rw [hc x, hA]
  simp [E.exp_zero]

end BMSZ.Counting.Analytic
