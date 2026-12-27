import CombUnipotent.Analysis.OpenCellClosureTensorDeriv

/-! # Smoothness on the full projective tensor product -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open UniformSpace

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]

variable [T2Space F] {T : ℝ → F →L[ℂ] F}

theorem Smooth.order (n : ℕ) (h : Smooth T) (z : CompletedTensor E F)
    (L : CompletedTensor E F →L[ℂ] ℂ) :
    ContDiff ℝ n (fun u ↦ L (right E (T u) z)) := by
  induction n generalizing T with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact L.continuous.comp (right_continuous
      (fun y ↦ Kernel.weak_smooth_continuous (h y)) _)
  | succ n ih =>
    obtain ⟨R,hs,hr⟩ := h.differential
    have hh (t) := right_derivative (T := T) (R := R) t (hr t) z L
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hh t).differentiableAt,by simp,?_⟩
    have hd : deriv (fun u ↦ L (right E (T u) z)) = fun u ↦ L (right E (R u) z) :=
      funext fun u ↦ (hh u).deriv
    rw [hd]
    exact ih hs

theorem Smooth.tensor (h : Smooth T) : Smooth (right E ∘ T) := by
  intro z L
  rw [contDiff_infty]
  exact fun n ↦ h.order n z L

variable {H : Type*} {V : Set (ℝ → H)} {ρ : H → F →L[ℂ] F}

theorem tensor_weak (h : ∀ p ∈ V, Smooth (ρ ∘ p)) :
    WeakOn (right E ∘ ρ) V := by
  intro p hp z L
  exact (h p hp).order 2 z L

end Closure
end BMSZ.Analysis.OpenCell
