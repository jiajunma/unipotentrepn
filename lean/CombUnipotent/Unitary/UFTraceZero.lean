import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceIdentify
import CombUnipotent.Unitary.UFTraceDegree
import CombUnipotent.Unitary.UFWordSymbol
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A scalar symmetrized trace word forces its power trace to vanish. -/
theorem frequency_trace_zero (B : ι → Matrix κ κ ℂ) (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (r : ℕ) (hr : 0 < r) (b : ℂ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hu : ∀ n, ‖u n‖ = 1) (hz : Tendsto h atTop (𝓝 0)) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ a : List ι, a.length < r → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)‖ ≤ C) (hid : ∀ n, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map B).prod)) • frequencyWord (D n) (List.ofFn (t.1 ∘ t.2)) (u n)) = b • (u n)) : Matrix.trace ((∑ i, (ξ i : ℂ) • B i) ^ r) = 0 := by
  rw [← frequency_trace_identify B ξ r]
  exact frequency_word_symbol D u h ξ r hr
    (Finset.univ : Finset ((Fin r → ι) × Equiv.Perm (Fin r)))
    (fun t : (Fin r → ι) × Equiv.Perm (Fin r) => List.ofFn (t.1 ∘ t.2))
    (fun t : (Fin r → ι) × Equiv.Perm (Fin r) =>
      (Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ *
        Matrix.trace ((((List.ofFn t.1)).map B).prod))
    b hs hu hz he hb
    (fun t _ => (frequency_trace_degree r t).le) hid

end BMSZ.Theory.Paper.JAMS
