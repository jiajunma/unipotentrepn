import CombUnipotent.Theory.WavefrontColumnPointwise

/-! # Finite identities of weak vector integrals -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {I E P : Type} [Fintype I] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [T2Space E] [PolynormableSpace ℂ E] [MeasurableSpace P] {dp : Measure P}

theorem finite_integral {v : P → E} {y : E} {b : I → P → E} {z : I → E}
    (r : Frechet.Represents dp v y) (e : ∀ i, Frechet.Represents dp (b i) (z i))
    (c : I → ℂ) (h : ∀ p, v p = ∑ i, c i • b i p) : y = ∑ i, c i • z i := by
  apply Frechet.Represents.unique r
  intro L
  refine ⟨(r L).1,?_⟩
  simp only [h,map_sum,map_smul,smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ ↦ ((e i L).1).const_mul (c i))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(e i L).2,integral_const_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
