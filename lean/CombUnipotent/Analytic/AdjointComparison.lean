import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Adjoint equivariance and rigidity from the local exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem intertwines_adjoint {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (k : G) (x : L) :
    A (D.adj k x) = E.adj (φ k) (A x) := by
  apply exp_line_unique E
  apply Filter.Eventually.of_forall
  intro z
  calc
    E.exp (z • A (D.adj k x)) = E.exp (A (D.adj k (z • x))) := by
      simp only [map_smul]
    _ = φ (D.exp (D.adj k (z • x))) := (hc _).symm
    _ = φ (k * D.exp (z • x) * k⁻¹) := by rw [D.conjugate]
    _ = φ k * φ (D.exp (z • x)) * (φ k)⁻¹ := by
      simp only [map_mul, map_inv]
    _ = φ k * E.exp (A (z • x)) * (φ k)⁻¹ := by rw [hc (z • x)]
    _ = φ k * E.exp (z • A x) * (φ k)⁻¹ := by
      simp only [map_smul]
    _ = E.exp (E.adj (φ k) (z • A x)) := (E.conjugate (φ k) (z • A x)).symm
    _ = E.exp (z • E.adj (φ k) (A x)) := by
      simp only [map_smul]

theorem joint_rigidity {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G] (ψ : G →* H)
    (B : L →ₗ[ℂ] M) (hd : ExpCompatible D E ψ B) :
    φ = ψ ↔ A = B := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply exp_line_unique E
    apply Filter.Eventually.of_forall
    intro z
    rw [← A.map_smul, ← B.map_smul, ← hc (z • x), ← hd (z • x), h]
  · intro h
    apply hom_ext_exp D φ ψ
    intro x
    rw [hc x, hd x, h]

theorem compatible_injective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hf : Function.Injective φ) :
    Function.Injective A := by
  intro x y h
  apply exp_line_unique D
  exact Filter.Eventually.of_forall fun z => hf (by
    rw [hc, hc, map_smul, map_smul, h])

theorem compatible_kernel_lines {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (x : L) :
    A x = 0 ↔ ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), D.exp (z • x) ∈ φ.ker := by
  constructor
  · intro hx
    apply Filter.Eventually.of_forall
    intro z
    rw [exp_kernel_criterion D E φ A hc, map_smul, hx, smul_zero, E.exp_zero]
  · intro h
    apply exp_line_unique E
    filter_upwards [h] with z hz
    rw [exp_kernel_criterion D E φ A hc, map_smul] at hz
    rw [smul_zero, E.exp_zero]
    exact hz

theorem exp_center_lines {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (x : L) :
    (∀ z : ℂ, D.exp (z • x) ∈ Subgroup.center G) ↔ ∀ k : G, D.adj k x = x := by
  constructor
  · intro h k
    apply exp_line_unique D
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hc : Commute k (D.exp (z • x)) := by
      have hk := Subgroup.mem_center_iff.mp (h z) k
      first
      | exact hk
      | exact hk.symm
    calc
      D.exp (z • D.adj k x) = D.exp (D.adj k (z • x)) := by rw [map_smul]
      _ = k * D.exp (z • x) * k⁻¹ := D.conjugate k (z • x)
      _ = D.exp (z • x) := by
        rw [hc.eq]
        simp [mul_assoc]
  · intro h z
    apply Subgroup.mem_center_iff.mpr
    intro k
    have hconj : D.exp (z • x) = k * D.exp (z • x) * k⁻¹ := by
      calc
        D.exp (z • x) = D.exp (D.adj k (z • x)) := by rw [map_smul, h k]
        _ = k * D.exp (z • x) * k⁻¹ := D.conjugate k (z • x)
    have hcomm : Commute k (D.exp (z • x)) := by
      change k * D.exp (z • x) = D.exp (z • x) * k
      calc
        k * D.exp (z • x) = (k * D.exp (z • x) * k⁻¹) * k := by
          simp [mul_assoc]
        _ = D.exp (z • x) * k := by rw [← hconj]
    first
    | exact hcomm.eq
    | exact hcomm.eq.symm

theorem exp_commute_lines {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (k : G) (x : L) :
    (∀ᶠ z : ℂ in 𝓝 (0 : ℂ), Commute k (D.exp (z • x))) ↔ D.adj k x = x := by
  constructor
  · intro h
    apply exp_line_unique D
    filter_upwards [h] with z hz
    rw [← map_smul, D.conjugate, hz.eq, mul_inv_cancel_right]
  · intro h
    apply Filter.Eventually.of_forall
    intro z
    change k * D.exp (z • x) = D.exp (z • x) * k
    have he := congrArg (fun g : G => g * k) (D.conjugate k (z • x))
    simpa only [map_smul, h, mul_inv_cancel_right, inv_mul_cancel_right] using he.symm

theorem adjoint_unique {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (B : G →* (L ≃ₗ[ℂ] L)) (hb : ∀ (k : G)
    (x : L), D.exp (B k x) = k * D.exp x * k⁻¹) :
    B = D.adj := by
  apply MonoidHom.ext
  intro k
  apply LinearEquiv.ext
  intro x
  apply exp_line_unique D
  apply Filter.Eventually.of_forall
  intro z
  calc
    D.exp (z • (B k) x) = D.exp (B k (z • x)) := by rw [map_smul]
    _ = k * D.exp (z • x) * k⁻¹ := hb k (z • x)
    _ = D.exp ((D.adj k) (z • x)) := (D.conjugate k (z • x)).symm
    _ = D.exp (z • (D.adj k) x) := by rw [map_smul]

theorem compatible_fix_range {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) {k : G} (hk : k ∈ φ.ker) (x : L) :
    A (D.adj k x - x) = 0 := by
  rw [map_sub, sub_eq_zero]
  apply exp_line_unique E
  apply Filter.Eventually.of_forall
  intro z
  have hφk : φ k = 1 := by
    simpa using hk
  calc
    E.exp (z • A (D.adj k x)) = E.exp (A (D.adj k (z • x))) := by
      apply congrArg E.exp
      simp only [map_smul]
    _ = φ (D.exp (D.adj k (z • x))) := (hc _).symm
    _ = φ (k * D.exp (z • x) * k⁻¹) :=
      congrArg φ (D.conjugate k (z • x))
    _ = φ (D.exp (z • x)) := by
      simp only [map_mul, map_inv, hφk, inv_one, one_mul, mul_one]
    _ = E.exp (A (z • x)) := hc _
    _ = E.exp (z • A x) := by rw [map_smul]

end BMSZ.Counting.Analytic
