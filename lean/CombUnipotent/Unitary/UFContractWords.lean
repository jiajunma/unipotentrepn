import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFTraceThrough
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The scaled scalar equations give the finite trace vanishings in the native basis. -/
theorem frequency_contract_words (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hu : ∀ n, ‖u n‖ = 1) (hz : Tendsto h atTop (𝓝 0)) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D n i) (w) (u n)‖ ≤ C) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ n, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord (D n) (List.ofFn (t.1 ∘ t.2)) (u n)) = b • (u n)) :
    ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → Matrix.trace ((∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) = 0 := by
  exact frequency_trace_through (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val) D u h ξ hs hu hz he hb hid

end BMSZ.Theory.Paper.JAMS
