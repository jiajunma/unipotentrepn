import CombUnipotent.Annihilator.HarishChandra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! # Real and imaginary tests for complex matrix coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

theorem test_parts_unique {A : SmoothGroup} (u v p q : A.Test)
    (h : ∀ g, (u g : ℂ) + Complex.I * v g = (p g : ℂ) + Complex.I * q g) :
    u = p ∧ v = q := by
  constructor
  · apply DFunLike.ext
    intro g
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re (h g)
  · apply DFunLike.ext
    intro g
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im (h g)

theorem derivation_real_constant {A : SmoothGroup} (X : A.lie) (c : ℝ) :
    X (c • (1 : A.Test)) = 0 := by
  have h : X (1 : A.Test) = 0 := X.toDerivation.map_one_eq_zero
  rw [map_smul, h, smul_zero]

theorem complex_differential_add {A : SmoothGroup} (X : A.lie) {f g : A.G → ℂ} {z w : ℂ}
    (hf : A.Differential X f z) (hg : A.Differential X g w) :
    A.Differential X (fun t ↦ f t + g t) (z + w) := by
  rcases hf with ⟨u, v, hfu, hzu⟩
  rcases hg with ⟨p, q, hgp, hwp⟩
  subst z
  subst w
  refine ⟨u + p, v + q, ?_, ?_⟩
  · intro t
    change f t + g t =
      (((u + p) t : ℝ) : ℂ) + Complex.I * (((v + q) t : ℝ) : ℂ)
    rw [hfu t, hgp t]
    have hu : (u + p) t = u t + p t := by simp
    have hv : (v + q) t = v t + q t := by simp
    rw [hu, hv]
    push_cast
    ring
  · have hup : X (u + p) 1 = X u 1 + X p 1 := by
      simpa using congrArg (fun F => F (1 : A.G)) (map_add X u p)
    have hvq : X (v + q) 1 = X v 1 + X q 1 := by
      simpa using congrArg (fun F => F (1 : A.G)) (map_add X v q)
    rw [hup, hvq]
    push_cast
    ring

theorem left_test_value {A : SmoothGroup} (X : A.lie) (g : A.G) (u : A.Test) :
    X (u.comp (𝑳 𝓘(ℝ,A.E) g)) 1 = X u g := by
  rw [← LeftInvariantDerivation.comp_L, ContMDiffMap.comp_apply, L_apply, mul_one]

theorem left_test_differential {A : SmoothGroup} (X : A.lie) (u v : A.Test) (g : A.G) :
    A.Differential X (fun t ↦ (u (g * t) : ℂ) + Complex.I * v (g * t)) ((X u g : ℂ) + Complex.I * X v g) := by
  refine ⟨u.comp (𝑳 𝓘(ℝ, A.E) g), v.comp (𝑳 𝓘(ℝ, A.E) g), ?_, ?_⟩
  · intro t
    rfl
  · rw [← LeftInvariantDerivation.comp_L, ← LeftInvariantDerivation.comp_L]
    simp only [ContMDiffMap.comp_apply, L_apply, mul_one]

theorem test_derivation_add {A : SmoothGroup} (X Y : A.lie) (u v : A.Test) :
    ((X + Y) u 1 : ℂ) + Complex.I * (X + Y) v 1 = ((X u 1 : ℂ) + Complex.I * X v 1) + ((Y u 1 : ℂ) + Complex.I * Y v 1) := by
  change (((X u 1 + Y u 1 : ℝ) : ℂ) + Complex.I * ((X v 1 + Y v 1 : ℝ) : ℂ)) = ((X u 1 : ℂ) + Complex.I * X v 1) + ((Y u 1 : ℂ) + Complex.I * Y v 1)
  push_cast
  ring

theorem test_derivation_smul {A : SmoothGroup} (X : A.lie) (r : ℝ) (u v : A.Test) :
    ((r • X) u 1 : ℂ) + Complex.I * (r • X) v 1 = (r : ℂ) * ((X u 1 : ℂ) + Complex.I * X v 1) := by
  change ((r * X u 1 : ℝ) : ℂ) + Complex.I * ((r * X v 1 : ℝ) : ℂ) = _
  push_cast
  ring

theorem test_derivation_bracket {A : SmoothGroup} (X Y : A.lie) (u v : A.Test) :
    (⁅X, Y⁆ u 1 : ℂ) + Complex.I * ⁅X, Y⁆ v 1 = ((X (Y u) 1 : ℂ) + Complex.I * X (Y v) 1) - ((Y (X u) 1 : ℂ) + Complex.I * Y (X v) 1) := by
  rw [LeftInvariantDerivation.commutator_apply, LeftInvariantDerivation.commutator_apply]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, Complex.ofReal_sub]
  ring

theorem coefficient_left_mul {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U) (v : U) (L : Dual ℂ U) (g t : A.G) :
    (L.comp (ρ g)) (ρ t v) = L (ρ (g * t) v) := by rw [map_mul]; rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
