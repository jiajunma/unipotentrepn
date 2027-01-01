import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The reciprocal dyadic scales converge to zero for every cofinal choice. -/
theorem dyadic_mesh_tendsto (n : ℕ → ℕ) (hn : ∀ i : ℕ, i ≤ n i) :
    Tendsto (fun i => ((2 : ℝ)^(n i))⁻¹) atTop (𝓝 0) := by
  have hn' : Tendsto n atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.Eventually.of_forall hn) tendsto_id
  have hp : Tendsto (fun i => (2 : ℝ) ^ n i) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    simpa only [Function.comp_def] using hpow.comp hn'
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa only [Function.comp_def] using hinv.comp hp

end BMSZ.Theory.Paper.JAMS
