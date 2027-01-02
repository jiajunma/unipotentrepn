import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceZero
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- All positive traces through the matrix size vanish for the same frequency list. -/
theorem frequency_trace_through (B : ι → Matrix κ κ ℂ) (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hu : ∀ n, ‖u n‖ = 1) (hz : Tendsto h atTop (𝓝 0)) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ a : List ι, a.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)‖ ≤ C) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ n, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map B).prod)) • frequencyWord (D n) (List.ofFn (t.1 ∘ t.2)) (u n)) = b • (u n)) : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → Matrix.trace ((∑ i, (ξ i : ℂ) • B i) ^ r) = 0 := by
  intro r hr hle
  obtain ⟨b, hb0⟩ := hid r hr hle
  exact frequency_trace_zero B D u h ξ r hr b hs hu hz he
    (fun a ha => hb a (lt_of_lt_of_le ha hle)) hb0

end BMSZ.Theory.Paper.JAMS
