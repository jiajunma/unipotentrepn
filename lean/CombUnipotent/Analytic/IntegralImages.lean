import CombUnipotent.Analytic.GradingEquivalence
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.TripleComparison
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.AdLines
import CombUnipotent.Analytic.ObstructionGroup

/-! # Detecting integrality and evenness after an exponential comparison -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem semisimple_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M)
    (x : L) :
    SemisimpleElement (A x) ↔ SemisimpleElement x := by
  constructor
  · intro hx
    have h := map_semisimple A.symm.toLieHom A.symm.surjective hx
    change SemisimpleElement (A.symm (A x)) at h
    rw [A.symm_apply_apply] at h
    exact h
  · intro hx
    exact map_semisimple A.toLieHom A.surjective hx

theorem integral_map_surjective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLinearMap) (ha : Function.Surjective A) {p x : L}
    (hx : AnalyticallyIntegral D p x) :
    AnalyticallyIntegral E (A p) (A x) := by
  apply (period_trivial_iff E (A p) (A x)).mpr
  refine ⟨map_semisimple A ha hx.1, ?_⟩
  have h := ((period_trivial_iff D p x).mp hx).2
  exact (period_image D E φ A.toLinearMap hc p x).symm.trans
    ((congrArg φ h).trans (map_one φ))

theorem integral_image_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (p x : L) :
    AnalyticallyIntegral E (A p) (A x) ↔ SemisimpleElement x ∧ periodDefect D p x ∈ φ.ker := by
  rw [period_trivial_iff E, MonoidHom.mem_ker,
    period_image D E φ A.toLieHom.toLinearMap hc]
  constructor
  · rintro ⟨hx, hp⟩
    have h := map_semisimple A.symm.toLieHom A.symm.surjective hx
    change SemisimpleElement (A.symm (A x)) at h
    rw [A.symm_apply_apply] at h
    exact ⟨h, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨map_semisimple A.toLieHom A.surjective hx, hp⟩

theorem even_image_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (p : L) {h e f : L} (t : Triple h e f) :
    AnalyticallyEven E (A p) (A h) ↔ neutralDefect D p h ∈ φ.ker := by
  have hs : SemisimpleElement (A h) :=
    map_semisimple A.toLieHom A.surjective
      (show SemisimpleElement h from neutral_span t)
  rw [analytic_equation E (A p) hs, MonoidHom.mem_ker,
    neutral_defect_image D E φ A.toLieHom.toLinearMap hc]
  change neutralExp E (A h) = neutralExp E (A p) ↔
    neutralExp E (A h) * (neutralExp E (A p))⁻¹ = 1
  exact mul_inv_eq_one.symm

theorem integral_reflected {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (hi : Function.Injective φ) {p x : L}
    (hx : AnalyticallyIntegral E (A p) (A x)) :
    AnalyticallyIntegral D p x := by
  apply (period_trivial_iff D p x).mpr
  constructor
  · have h := map_semisimple A.symm.toLieHom A.symm.surjective hx.1
    change SemisimpleElement (A.symm (A x)) at h
    rw [A.symm_apply_apply] at h
    exact h
  · apply hi
    calc
      φ (periodDefect D p x) = periodDefect E (A p) (A x) :=
        period_image D E φ A.toLieHom.toLinearMap hc p x
      _ = 1 := ((period_trivial_iff E (A p) (A x)).mp hx).2
      _ = φ 1 := (map_one φ).symm

theorem even_map_surjective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLinearMap) (ha : Function.Surjective A) {p h : L}
    (hh : AnalyticallyEven D p h) :
    AnalyticallyEven E (A p) (A h) := by
  obtain ⟨hs, he⟩ := (analytic_at_half D p h).mp hh
  apply (analytic_at_half E (A p) (A h)).mpr
  constructor
  · have hm := map_semisimple A ha hs
    change SemisimpleElement (A.toLinearMap ((2 : ℂ)⁻¹ • h)) at hm
    rw [map_smul] at hm
    exact hm
  · apply mul_inv_eq_one.mp
    change neutralDefect E (A.toLinearMap p) (A.toLinearMap h) = 1
    rw [← neutral_defect_image D E φ A.toLinearMap hc p h]
    simp [neutralDefect, he]

theorem period_group_injective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective φ) (p x y : L) :
    periodDefect E (A p) (A x) = periodDefect E (A p) (A y) ↔ D.exp ((2 * π * Complex.I : ℂ) • x) = D.exp ((2 * π * Complex.I : ℂ) • y) := by
  rw [← period_image D E φ A hc p x, ← period_image D E φ A hc p y, hi.eq_iff]
  unfold periodDefect
  exact mul_right_cancel_iff

theorem semisimple_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {x y : L} (hy : y ∈ adjointOrbit D x)
    (hx : SemisimpleElement x) :
    SemisimpleElement y := by
  obtain ⟨k, rfl⟩ := hy
  let T : L →ₗ⁅ℂ⁆ L :=
    { (D.adj k).toLinearMap with
      map_lie' := by
        intro a b
        exact D.bracket k a b }
  exact map_semisimple T (D.adj k).surjective hx

theorem semisimple_smul_iff {L : Type*} [ComplexLie L] {a : ℂ} (ha : a ≠ 0) (x : L) :
    SemisimpleElement (a • x) ↔ SemisimpleElement x := by
  constructor
  · intro h
    simpa only [inv_smul_smul₀ ha] using semisimple_smul h a⁻¹
  · intro h
    exact semisimple_smul h a

end BMSZ.Counting.Analytic
