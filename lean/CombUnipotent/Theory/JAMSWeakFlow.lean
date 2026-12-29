import CombUnipotent.Theory.JAMSRadialEstimate
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Weak derivatives of a one-parameter action and the singular Casimir relations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The weak derivative at the identity determines derivatives on either
side of the orbit. The Lie operator is only assumed to be linear. -/
def WeakFlow (A : ℝ → V →L[ℂ] V) (H : Module.End ℂ V) : Prop :=
  (∀ v, A 0 v = v) ∧ (∀ s t v, A (s + t) v = A s (A t v)) ∧
    ∀ (v : V) (l : V →L[ℂ] ℂ), HasDerivAt (fun s ↦ l (A s v)) (l (H v)) 0

variable {A : ℝ → V →L[ℂ] V} {H : Module.End ℂ V}

theorem shift_from_zero {g : ℝ → ℂ} {y : ℂ} (hg : HasDerivAt g y 0) (t : ℝ) :
    HasDerivAt (fun s ↦ g (s - t)) y t := by
  have hf : HasDerivAt (fun s ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hg' : HasDerivAt g y (t - t) := by rwa [sub_self]
  simpa only [Function.comp_def, one_smul, mul_one] using hg'.scomp t (h := fun s ↦ s - t) hf

theorem weak_left (h : WeakFlow A H) (v : V) (l : V →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ l (A s v)) (l (H (A t v))) t := by
  have h' := shift_from_zero (h.2.2 (A t v) l) t
  simp only [← h.2.1, sub_add_cancel] at h'
  exact h'

theorem weak_right (h : WeakFlow A H) (v : V) (l : V →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ l (A s v)) (l (A t (H v))) t := by
  have h' := shift_from_zero (h.2.2 v (l.comp (A t))) t
  simp only [ContinuousLinearMap.comp_apply, ← h.2.1, add_sub_cancel] at h'
  exact h'

/-- The split diagonal conjugates the two root operators in opposite
directions. The trace Casimir is normalized at the parameter $[1,1]$. -/
def RootIdentities (A : ℝ → V →L[ℂ] V) (H K E F : Module.End ℂ V) : Prop :=
  (∀ v, K v = E v - F v) ∧
  (∀ v, K (E v) - E (K v) = H v) ∧
  (∀ v, H (H v) + (2 : ℂ) • H v + (4 : ℂ) • F (E v) = -v) ∧
  (∀ t v, E (A t v) = b t • A t (E v)) ∧
  (∀ t v, A t (F v) = b t • F (A t v))

/-- Multiplication by the square root of the modular character along
the positive direction. -/
def radialForm (A : ℝ → V →L[ℂ] V) (l : V →L[ℂ] ℂ) (t : ℝ) : V →L[ℂ] ℂ :=
  (Real.exp t : ℂ) • l.comp (A t)

theorem radial_apply (l : V →L[ℂ] ℂ) (t : ℝ) (v : V) :
    radialForm A l t v = (Real.exp t : ℂ) * l (A t v) := rfl

end BMSZ.Theory.Paper.JAMS.RankTwo
