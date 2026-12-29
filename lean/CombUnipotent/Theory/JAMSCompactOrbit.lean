import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Detection, compact orbit spans and weak differentiation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal


theorem finite_from_detection {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [Nontrivial V] [SeparatingDual ℂ V] (P : V → Prop)
    (h : ∀ L : V →L[ℂ] ℂ, (∀ v, P v → L v = 0) → ∀ x, L x = 0) :
    ∃ v, v ≠ 0 ∧ P v := by
  classical
  by_contra hn
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (x := x) hx
  apply hL
  refine h L ?_ x
  intro v hv
  have hv0 : v = 0 := by
    by_contra hv0
    exact hn ⟨v, hv0, hv⟩
  simp [hv0]

theorem vanishing_derivative {f : ℝ → ℂ} {b : ℂ} (h : HasDerivAt f b 0) (hf : ∀ t, f t = 0) :
    b = 0 := by
  have hfeq : f = fun _ => 0 := funext hf
  rw [hfeq] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

end BMSZ.Theory.Paper.JAMS.Minimal
