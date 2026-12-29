import CombUnipotent.Symmetric.MarkedFieldTests
import CombUnipotent.Symmetric.MarkedFieldTranslate

/-! # The product rule for complex coefficients on a real Lie group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

variable {A : SmoothGroup}

theorem differential_test_value {X : A.lie} {f : A.G → ℂ} {z : ℂ}
    (h : A.Differential X f z) {u v : A.Test}
    (hf : ∀ g, f g = (u g : ℂ) + Complex.I * v g) :
    z = (X u 1 : ℂ) + Complex.I * X v 1 := by
  obtain ⟨p, q, hp, hz⟩ := h
  obtain ⟨rfl, rfl⟩ := test_parts_unique p q u v (fun g ↦ (hp g).symm.trans (hf g))
  exact hz

theorem complex_differential_unique {X : A.lie} {f : A.G → ℂ} {z w : ℂ}
    (h : A.Differential X f z) (k : A.Differential X f w) : z = w := by
  obtain ⟨p, q, hp, hw⟩ := k
  exact (differential_test_value h hp).trans hw.symm

theorem complex_differential_const (X : A.lie) (c : ℂ) :
    A.Differential X (fun _ ↦ c) 0 := by
  refine ⟨c.re • (1 : A.Test), c.im • (1 : A.Test), ?_, ?_⟩
  · intro g
    change c = ((c.re * 1 : ℝ) : ℂ) + Complex.I * ((c.im * 1 : ℝ) : ℂ)
    rw [mul_one, mul_one, mul_comm Complex.I, Complex.re_add_im]
  · rw [derivation_real_constant, derivation_real_constant]
    change (0 : ℂ) = ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
    simp

theorem complex_differential_mul (X : A.lie) {f g : A.G → ℂ} {z w : ℂ}
    (hf : A.Differential X f z) (hg : A.Differential X g w) :
    A.Differential X (fun t ↦ f t * g t) (z * g 1 + f 1 * w) := by
  obtain ⟨u, v, hu, rfl⟩ := hf
  obtain ⟨p, q, hp, rfl⟩ := hg
  refine ⟨u * p - v * q, u * q + v * p, ?_, ?_⟩
  · intro t
    change f t * g t = _
    rw [hu t, hp t]
    change _ = ((u t * p t - v t * q t : ℝ) : ℂ) +
      Complex.I * ((u t * q t + v t * p t : ℝ) : ℂ)
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · rw [hp 1, hu 1, map_sub, map_add]
    change _ = ((X (u * p) 1 - X (v * q) 1 : ℝ) : ℂ) +
      Complex.I * ((X (u * q) 1 + X (v * p) 1 : ℝ) : ℂ)
    simp only [test_product_apply]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem complex_differential_scale (X : A.lie) (c : ℂ) {f : A.G → ℂ} {z : ℂ}
    (hf : A.Differential X f z) :
    A.Differential X (fun t ↦ c * f t) (c * z) := by
  simpa only [zero_mul, zero_add] using
    complex_differential_mul X (complex_differential_const X c) hf

end BMSZ.Counting.Symmetric.Marked.Cartan
