import CombUnipotent.Analysis.SharpForward

/-! # An optimal exponent for the first absolute integral and for a fixed phase -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

variable {μ η : ℝ} {φ : A.G → ℂ} {f : S.G → ℂ}

theorem forced (hS : 0 < S.sig.rank) (hT : 0 < A.sig.rank)
    (hη : ∀ W : ℝ, S.sig.kind.nu S.sig.dim < η + W →
      Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta (ActualMargins.first S.sig A.sig μ)
        (last S.sig A.sig W)) : η ≤ Symplectic.corrected S.sig A.sig μ := by
  by_contra! hx
  let ν := S.sig.kind.nu S.sig.dim
  have hw := hη (ν - Symplectic.corrected S.sig A.sig μ) (by unfold ν; linarith)
  obtain ⟨_,h₁,h₂⟩ := (both hS hT).mp hw
  have h₃ : loss S.sig.kind.delta (ActualMargins.first S.sig A.sig μ) <
      last S.sig A.sig (ν - Symplectic.corrected S.sig A.sig μ) :=
    max_lt (by linarith) h₁
  unfold last ν Symplectic.corrected at h₃
  linarith

include P h in
theorem optimal (hS : 0 < S.sig.rank) (hT : 0 < A.sig.rank) (ha : Attains A μ φ)
    (hφ : Measurable φ) (hi : ∀ g, Integrable (slice B φ g) A.dg)
    (hf : ∀ g, absolute B φ g ≤ ‖f g‖) (hu : Upper S η f) :
    η ≤ Symplectic.corrected S.sig A.sig μ := by
  apply forced hS hT
  intro W hw
  exact joint_necessary P h ha (Last.real S W) (test_forward hφ hi hf hu hw)

def Aligned (B : Oscillator (S.G × A.G) l) (φ : A.G → ℂ) :=
  ∀ g : S.G, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, slice B φ g x = u * ‖slice B φ g x‖

theorem Aligned.absolute_eq (ha : Aligned B φ) (g : S.G) :
    absolute B φ g = ‖average B φ g‖ := by
  obtain ⟨u,hu,h⟩ := ha g
  have he : average B φ g = u * (absolute B φ g : ℂ) := by
    unfold absolute average
    rw [← integral_complex_ofReal,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall h)
  rw [he,norm_mul,hu,one_mul,Complex.norm_real]
  exact (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm

include P h in
theorem aligned_optimal (hS : 0 < S.sig.rank) (hT : 0 < A.sig.rank) (ha : Attains A μ φ)
    (hφ : Measurable φ) (hi : ∀ g, Integrable (slice B φ g) A.dg) (hA : Aligned B φ)
    (hu : Upper S η (average B φ)) :
    η ≤ Symplectic.corrected S.sig A.sig μ :=
  optimal P h hS hT ha hφ hi (fun g ↦ (hA.absolute_eq g).le) hu

end BMSZ.Analysis.Sharp
