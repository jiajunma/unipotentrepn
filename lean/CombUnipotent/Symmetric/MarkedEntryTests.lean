import CombUnipotent.Symmetric.MarkedWordRegular
import CombUnipotent.Symmetric.MarkedFieldCoefficient

/-! # Finite matrix expansions and the test calculus for inverse entries -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open BMSZ.Counting.Symmetric.Marked.Cartan

theorem complex_differential_sum {A : SmoothGroup} (X : A.lie) {ι : Type} (s : Finset ι)
    (f : ι → A.G → ℂ) (z : ι → ℂ) (h : ∀ i, A.Differential X (f i) (z i)) :
    A.Differential X (fun g ↦ ∑ i ∈ s, f i g) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact complex_differential_const X 0
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact complex_differential_add X (h i) ih

theorem complex_differential_sub {A : SmoothGroup} (X : A.lie) {f g : A.G → ℂ} {z w : ℂ}
    (hf : A.Differential X f z) (hg : A.Differential X g w) :
    A.Differential X (fun a ↦ f a - g a) (z - w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using complex_differential_add X hf (complex_differential_scale X (-1) hg)

theorem complex_smooth_inverse {A : SmoothGroup} (X : A.lie) {f : A.G → ℂ} {z : ℂ}
    (hf : A.Differential X f z) :
    ∃ w, A.Differential X (fun a ↦ f (a⁻¹)) w := by
  obtain ⟨u, v, hu, -⟩ := hf
  let r : C^∞⟮𝓘(ℝ, A.E), A.G; 𝓘(ℝ, A.E), A.G⟯ :=
    ⟨fun g ↦ g⁻¹, contMDiff_inv 𝓘(ℝ, A.E) ∞⟩
  exact ⟨_, u.comp r, v.comp r, fun a ↦ hu (a⁻¹), rfl⟩

theorem differential_vanishing_factor {A : SmoothGroup} (X : A.lie) {f g : A.G → ℂ} {w : ℂ}
    (hf : ∃ z, A.Differential X f z) (hg : A.Differential X g w) (h : g 1 = 0) :
    A.Differential X (fun a ↦ f a * g a) (f 1 * w) := by
  obtain ⟨z, hz⟩ := hf
  simpa only [h, mul_zero, zero_add] using complex_differential_mul X hz hg

theorem matrix_dual_expansion {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι]
    (B : Basis ι ℂ V) (v : V) (L : Dual ℂ V) (T : End ℂ V) :
    (∑ i, B.coord i v * L (T (B i))) = L (T v) := by
  change (∑ i, B.repr v i * L (T (B i))) = L (T v)
  have h := congrArg (L.comp T) (B.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] using h

theorem matrix_inverse_difference {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι]
    (B : Basis ι ℂ V) (v : V) (L : Dual ℂ V) (g : V ≃ₗ[ℂ] V) :
    L (g⁻¹ v) = L v - ∑ i, B.coord i (g⁻¹ v) * (L (g (B i)) - L (B i)) := by
  have h (P : Dual ℂ V) :
      (∑ i, B.coord i (g⁻¹ v) * P (B i)) = P (g⁻¹ v) := by
    change (∑ i, B.repr (g⁻¹ v) i * P (B i)) = P (g⁻¹ v)
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg P (B.sum_repr (g⁻¹ v))
  have h' :
      (∑ i, B.coord i (g⁻¹ v) * L (g (B i))) = L (g (g⁻¹ v)) :=
    h (L.comp g.toLinearMap)
  have hi : g (g⁻¹ v) = v := g.apply_symm_apply v
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h', h L, hi, sub_sub_cancel]

theorem product_on_end {V : Type} [AddCommGroup V] [Module ℂ V] (P Q : Dual ℂ (End ℂ V))
    (a b : ℂ) :
    ∃ R : Dual ℂ (End ℂ V), ∀ T, R T = P T * b + a * Q T := by
  refine ⟨b • P + a • Q, fun T => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm b (P T)]

theorem matrixAlgebra_induction {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : ((V ≃ₗ[ℂ] V) → ℂ) → Prop) (he : ∀ f ∈ matrixGenerators V, P f) (hc : ∀ c, P (fun _ ↦ c))
    (ha : ∀ f g, P f → P g → P (f + g)) (hm : ∀ f g, P f → P g → P (f * g)) (f : (V ≃ₗ[ℂ] V) → ℂ)
    (hf : f ∈ matrixAlgebra V) :
    P f := by
  unfold matrixAlgebra at hf
  exact Algebra.adjoin_induction (motive := fun x _ ↦ P x) he (fun c ↦ hc c) (fun x y _ _ h k ↦ ha x y h k) (fun x y _ _ h k ↦ hm x y h k) hf

end BMSZ.Counting.Symmetric.Marked.Cartan
