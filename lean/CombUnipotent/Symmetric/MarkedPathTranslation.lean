import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Real derivatives of translated tests on a complex path -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open scoped Derivation

theorem smooth_joint_translation {A : SmoothGroup} (p : ℂ → A.G)
    (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p) (u : A.Test) :
    ContMDiff (𝓘(ℝ,A.E).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry (fun (g : A.G) (z : ℂ) ↦ u (g * p z))) := by
  have h : ContMDiff (𝓘(ℝ,A.E).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,A.E) ∞ (fun q : A.G × ℂ ↦ q.1 * p q.2) := contMDiff_fst.mul (hp.comp contMDiff_snd)
  exact u.contMDiff.comp h

theorem smooth_path_test {A : SmoothGroup} (p : ℂ → A.G) (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p)
    (u : A.Test) (g : A.G) :
    DifferentiableAt ℝ (fun z ↦ u (g * p z)) 0 := by
  have hmul : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ (fun z ↦ g * p z) :=
    (contMDiff_const (c := g)).mul hp
  have h : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun z ↦ u (g * p z)) :=
    u.contMDiff.comp hmul
  exact (contMDiff_iff_contDiff.mp h).differentiable (by simp) 0

theorem smooth_constant_evaluation {A : SmoothGroup} {F : A.G → ℂ →L[ℝ] ℝ}
    (h : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞ F) (t : ℂ) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℝ) ∞ (fun g ↦ F g t) := by
  exact ContMDiff.clm_apply h contMDiff_const

theorem test_fderiv_scale {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f 0) (r : ℝ) (t : ℂ) :
    fderiv ℝ (r • f) 0 t = r * fderiv ℝ f 0 t := by
  rw [(hf.hasFDerivAt.const_smul r).fderiv]
  rfl

theorem test_fderiv_product {f k : ℂ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hk : DifferentiableAt ℝ k 0) (t : ℂ) :
    fderiv ℝ (f * k) 0 t = f 0 * fderiv ℝ k 0 t + k 0 * fderiv ℝ f 0 t := by
  rw [(hf.hasFDerivAt.mul hk.hasFDerivAt).fderiv]
  rfl

theorem test_left_at_one {A : SmoothGroup} (p : ℂ → A.G) (u : A.Test) (g : A.G) :
    (fun z ↦ (u.comp (𝑳 𝓘(ℝ,A.E) g)) (1 * p z)) = (fun z ↦ u (g * p z)) := by
  funext z
  rw [one_mul, ContMDiffMap.comp_apply, L_apply]

theorem test_fderiv_at_one {A : SmoothGroup} (p : ℂ → A.G) (u : A.Test) (t : ℂ) :
    fderiv ℝ (fun z ↦ u (1 * p z)) 0 t = fderiv ℝ (fun z ↦ u (p z)) 0 t := by
  simp only [one_mul]

end BMSZ.Counting.Symmetric.Marked.Cartan
