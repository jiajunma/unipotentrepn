import CombUnipotent.Symmetric.MarkedScalarLieForms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Real smooth parts and pointwise linearity of coefficient derivatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

theorem smooth_coefficient_re {A : SmoothGroup} (f : A.G → ℂ)
    (hf : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℝ) ∞ (fun g ↦ (f g).re) := by exact Complex.reCLM.contMDiff.comp hf

theorem smooth_coefficient_im {A : SmoothGroup} (f : A.G → ℂ)
    (hf : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℝ) ∞ (fun g ↦ (f g).im) := by
  exact Complex.imCLM.contMDiff.comp hf

theorem coefficient_parts {A : SmoothGroup} (f : A.G → ℂ) (g : A.G) :
    f g = ((f g).re : ℂ) + Complex.I * (f g).im := by
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (f g)).symm

theorem point_dual_add {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U)
    (X : A.lie) (F : U → Dual ℂ U → ℂ)
    (hF : ∀ v (L : Dual ℂ U), A.Differential X (fun a ↦ L (ρ a v)) (F v L))
    (v : U) (L K : Dual ℂ U) :
    F v (L + K) = F v L + F v K := by exact complex_differential_unique (hF v (L + K)) (coefficient_dual_add ρ X v L K (hF v L) (hF v K))

theorem point_dual_scale {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U)
    (X : A.lie) (F : U → Dual ℂ U → ℂ)
    (hF : ∀ v (L : Dual ℂ U), A.Differential X (fun a ↦ L (ρ a v)) (F v L))
    (v : U) (c : ℂ) (L : Dual ℂ U) :
    F v (c • L) = c * F v L := by
  exact complex_differential_unique (hF v (c • L)) (coefficient_dual_scale ρ X v L c (hF v L))

theorem point_vector_add {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U)
    (X : A.lie) (F : U → Dual ℂ U → ℂ)
    (hF : ∀ v (L : Dual ℂ U), A.Differential X (fun a ↦ L (ρ a v)) (F v L))
    (u v : U) (L : Dual ℂ U) :
    F (u + v) L = F u L + F v L := by
  exact complex_differential_unique (hF (u + v) L)
    (coefficient_vector_add ρ X u v L (hF u L) (hF v L))

theorem point_vector_scale {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U)
    (X : A.lie) (F : U → Dual ℂ U → ℂ)
    (hF : ∀ v (L : Dual ℂ U), A.Differential X (fun a ↦ L (ρ a v)) (F v L))
    (v : U) (c : ℂ) (L : Dual ℂ U) :
    F (c • v) L = c * F v L := by
  exact complex_differential_unique (hF (c • v) L)
    (coefficient_vector_scale ρ X v L c (hF v L))

theorem test_differential_pull {A B : SmoothGroup} (p : SmoothGroup.Map A B) (X : A.lie)
    {f : B.G → ℂ} {z : ℂ}
    (h : B.Differential (p.diff X) f z) :
    A.Differential X (fun g ↦ f (p.hom g)) z := by
  rcases h with ⟨u, v, hf, hz⟩
  refine ⟨u.comp ⟨p.hom, p.smooth⟩, v.comp ⟨p.hom, p.smooth⟩, fun g ↦ hf (p.hom g), ?_⟩
  rw [p.chain X u, p.chain X v] at hz
  exact hz

theorem real_derived_unique {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U)
    (d k : A.lie →ₗ⁅ℝ⁆ End ℂ U) (hd : DerivedCoefficients ρ d) (hk : DerivedCoefficients ρ k) :
    d = k := by
  apply DFunLike.ext
  intro X
  apply operator_dual_eq
  intro v L
  exact complex_differential_unique (hd X v L) (hk X v L)

end BMSZ.Counting.Symmetric.Marked.Cartan
