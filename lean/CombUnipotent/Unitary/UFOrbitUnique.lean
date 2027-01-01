import CombUnipotent.Unitary.UFOrbitSquared
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniqueness of the nearest point to zero in a real convex set. -/
theorem real_minimum_unique (C : Set V) (hc : Convex ℝ C) (v : V) (hm : v ∈ C) (hv : ‖(0 : V) - v‖ = ⨅ w : C, ‖(0 : V) - (w : V)‖) (u : V) (hu : u ∈ C) (he : ‖u‖ = ‖v‖) : u = v := by
  have hu_min : ‖(0 : V) - u‖ = ⨅ w : C, ‖(0 : V) - (w : V)‖ := by
    calc
      ‖(0 : V) - u‖ = ‖u‖ := by rw [zero_sub, norm_neg]
      _ = ‖v‖ := he
      _ = ‖(0 : V) - v‖ := by rw [zero_sub, norm_neg]
      _ = _ := hv
  have hv_sep := (norm_eq_iInf_iff_real_inner_le_zero hc hm).mp hv u hu
  have hu_sep := (norm_eq_iInf_iff_real_inner_le_zero hc hu).mp hu_min v hm
  exact (real_minimum_separates v u hv_sep hu_sep).symm

end BMSZ.Theory.Paper.JAMS
