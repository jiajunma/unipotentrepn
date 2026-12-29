import CombUnipotent.Symmetric.MarkedMatrixVelocity
import CombUnipotent.Symmetric.MarkedLinearLie
import CombUnipotent.Symmetric.MarkedUnitaryLie
import CombUnipotent.Symmetric.MarkedMatrixTopology
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Products of curves and extrema of matrix coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

theorem MatrixDerivative.product {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* V ≃ₗ[ℂ] V} {n : ℕ} (B : Basis (Fin n) ℂ V) {c d : ℝ → G} {X Y : End ℂ V}
    (hc : c 0 = 1) (hd : d 0 = 1) (hX : MatrixDerivative ρ c X) (hY : MatrixDerivative ρ d Y) :
    MatrixDerivative ρ (fun t ↦ c t * d t) (X + Y) := by
  intro v ℓ
  have h1 (w : V) : (1 : V ≃ₗ[ℂ] V) w = w := rfl
  have hexp (L : Dual ℂ V) (w : V) :
      ∑ i, B.coord i w * L (B i) = L w := by
    change ∑ i, B.repr w i * L (B i) = L w
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg L (B.sum_repr w)
  have hfun :
      (fun t : ℝ ↦ ∑ i, B.coord i (ρ (d t) v) * ℓ (ρ (c t) (B i))) =
      (fun t : ℝ ↦ ℓ (ρ (c t * d t) v)) := by
    funext t
    rw [map_mul, LinearEquiv.mul_apply]
    exact hexp (ℓ.comp (ρ (c t)).toLinearMap) (ρ (d t) v)
  have hder :
      (∑ i, (B.coord i (Y v) * ℓ (ρ (c 0) (B i)) +
        B.coord i (ρ (d 0) v) * ℓ (X (B i)))) = ℓ ((X + Y) v) := by
    simp only [hc, hd, map_one, h1,
      Finset.sum_add_distrib, LinearMap.add_apply, map_add]
    rw [hexp ℓ (Y v), add_comm]
    exact congrArg (fun z : ℂ ↦ z + ℓ (Y v)) (hexp (ℓ.comp X) v)
  rw [← hfun, ← hder]
  exact HasDerivAt.fun_sum fun i _ ↦
    (hY v (B.coord i)).fun_mul (hX (B i) ℓ)

theorem product_curve {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] {φ : G →* ℂ}
    {K : Subgroup G} {c d : ℝ → G} (hc : Continuous c) (hd : Continuous d) (hc₀ : c 0 = 1)
    (hd₀ : d 0 = 1) (hcK : ∀ t, c t ∈ K) (hdK : ∀ t, d t ∈ K)
    (hφ : DifferentiableAt ℝ (fun t ↦ φ (c t)) 0) (hψ : DifferentiableAt ℝ (fun t ↦ φ (d t)) 0) :
    Continuous (fun t ↦ c t * d t) ∧ c 0 * d 0 = 1 ∧ (∀ t, c t * d t ∈ K) ∧ DifferentiableAt ℝ (fun t ↦ φ (c t * d t)) 0 := by
  refine ⟨hc.mul hd, ?_, fun t ↦ K.mul_mem (hcK t) (hdK t), ?_⟩
  · rw [hc₀, hd₀, one_mul]
  · simp only [map_mul]
    exact hφ.mul hψ

theorem matrix_coordinates_mul {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (g h : V ≃ₗ[ℂ] V) :
    Frame.coordinates B (g * h) = Frame.coordinates B g * Frame.coordinates B h := by
  unfold Frame.coordinates
  rw [← LinearMap.toMatrix_comp]
  rfl

theorem continuous_coefficient {G : Type*} [Group G] [TopologicalSpace G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V) {ρ : G →* V ≃ₗ[ℂ] V}
    (h : Continuous fun g ↦ Frame.coordinates B (ρ g)) (v : V) (ℓ : Dual ℂ V) :
    Continuous fun g ↦ ℓ (ρ g v) := by
  have expand (f : Dual ℂ V) (w : V) :
      f w = ∑ i, B.repr w i * f (B i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      (congrArg f (B.sum_repr w)).symm
  have heq : (fun g ↦ ℓ (ρ g v)) =
      (fun g ↦ ∑ i, B.repr v i *
        ∑ j, Frame.coordinates B (ρ g) j i * ℓ (B j)) := by
    funext g
    calc
      ℓ (ρ g v) = ∑ i, B.repr v i * ℓ (ρ g (B i)) :=
        expand (ℓ.comp (ρ g).toLinearMap) v
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [expand ℓ (ρ g (B i))]
        apply congrArg (fun z : ℂ ↦ B.repr v i * z)
        apply Finset.sum_congr rfl
        intro j _
        apply congrArg (fun z : ℂ ↦ z * ℓ (B j))
        change B.repr (ρ g (B i)) j =
          LinearMap.toMatrix B B (ρ g).toLinearMap j i
        rw [LinearMap.toMatrix_apply] <;> rfl
  rw [heq]
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j _
  exact (h.matrix_elem j i).mul continuous_const

theorem exists_positive_max {G : Type*} [Group G] [TopologicalSpace G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : G →* V ≃ₗ[ℂ] V} {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (v : V) (ℓ : Dual ℂ V) (hn : ℓ v = 1)
    (h : Continuous fun g ↦ ℓ (ρ g v)) :
    ∃ g ∈ K, 0 < (ℓ (ρ g v)).re ∧ ∀ k ∈ K, (ℓ (ρ k v)).re ≤ (ℓ (ρ g v)).re := by
  obtain ⟨g, hg, hm⟩ := hK.exists_isMaxOn ⟨1, K.one_mem⟩
    (Complex.continuous_re.comp h).continuousOn
  refine ⟨g, hg, ?_, fun k hk ↦ hm hk⟩
  have h1 (w : V) : (1 : V ≃ₗ[ℂ] V) w = w := rfl
  have hcmp : (ℓ (ρ 1 v)).re ≤ (ℓ (ρ g v)).re := hm K.one_mem
  rw [map_one, h1, hn, Complex.one_re] at hcmp
  exact zero_lt_one.trans_le hcmp

theorem real_deriv_zero {f : ℝ → ℂ} {a : ℂ} (hd : HasDerivAt f a 0)
    (hm : ∀ t, (f t).re ≤ (f 0).re) :
    a.re = 0 := by
  have hg : HasDerivAt (fun t => (f t).re) a.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hmax : IsLocalMax (fun t => (f t).re) 0 :=
    Filter.Eventually.of_forall hm
  exact hmax.hasDerivAt_eq_zero hg

end BMSZ.Counting.Symmetric.Marked.Cartan
