import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Linear combinations of columns given by right multiplication. -/
def mixColumns (M : Matrix I I ℂ) (x : I → V) (i : I) : V :=
  ∑ j : I, M j i • x j

/-- The conjugation action on the finite Hilbert sum of columns. -/
def hilbertColumnAction (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V))
    (k : K) (x : PiLp 2 (fun _ : I => V)) : PiLp 2 (fun _ : I => V) :=
  WithLp.toLp 2 (fun i => U k (mixColumns (T k⁻¹) (fun j => x j) i))

/-- Evaluation on a scalar column, complex linear in both arguments. -/
def columnEvaluate (v : I → ℂ) (x : I → V) : V :=
  ∑ i : I, v i • x i

end BMSZ.Theory.Paper.JAMS
