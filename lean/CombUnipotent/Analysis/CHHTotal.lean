import CombUnipotent.Analysis.CHHColumn

/-! # Acting on all columns by the same test -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f : Fin r → G → ℂ}
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {τ : Action G Q} (hτ : ∀ z, Continuous fun g ↦ τ g z)

def GoodMatrix (F : Fin r → Fin r → G → ℂ) : Prop :=
  ∀ j, Good (fun i ↦ F i j)

variable {F : Fin r → Fin r → G → ℂ}

def applyMatrix (L : DualTest D r) (e : ℝ) (hF : GoodMatrix F) (i j : Fin r) : G → ℂ :=
  shift L e (hF j) i

omit [MeasurableSpace G] [BorelSpace G] in
theorem matrix_good (L : DualTest D r) (e : ℝ) (hF : GoodMatrix F) :
    GoodMatrix (applyMatrix L e hF) :=
  fun j ↦ shift_good L e (hF j)

omit [IsTopologicalGroup G] [Group G] [MeasurableSpace G] [BorelSpace G] in
theorem GoodMatrix.byRow (hF : GoodMatrix F) (i : Fin r) : Good (F i) :=
  fun j ↦ hF j i

omit [IsTopologicalGroup G] [Group G] [MeasurableSpace G] [BorelSpace G] in
theorem GoodMatrix.support (hF : GoodMatrix F) :
    ∃ S : Set G, IsCompact S ∧ ∀ i j, Function.support (F i j) ⊆ S := by
  choose S hS h using fun i ↦ (hF.byRow i).compact
  exact ⟨⋃ i, S i,isCompact_iUnion hS,fun i j ↦ (h i j).trans (Set.subset_iUnion S i)⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace Q] [CompactSpace D] in
theorem matrix_sum (w : Fin r → Q) (z : Fin r → Fin r → Q) :
    matrix D τ hτ w (fun i ↦ ∑ j, z j i) = ∑ j, matrix D τ hτ w (z j) := by
  ext i j g
  rw [Finset.sum_apply, Finset.sum_apply,sum_apply]
  simp only [matrix,coeff,ContinuousMap.coe_mk,map_sum,inner_sum]

omit [CompleteSpace Q] in
theorem dot_sum (w : Fin r → Q) (z : Fin r → Fin r → Q) :
    dot w (fun i ↦ ∑ j, z j i) = ∑ j, dot w (z j) := by
  simp only [dot,inner_sum]
  rw [Finset.sum_comm]

theorem total_shift (L : DualTest D r) (e : ℝ) (v : Fin r → Q)
    (hF : GoodMatrix F) (w : Fin r → Q) :
    dot w (total dg τ v (applyMatrix L e hF)) =
      L (matrix D τ hτ w (total dg τ v F)) + (e:ℂ) * dot w (total dg τ v F) := by
  let z (j : Fin r) := column dg τ (v j) (fun i ↦ F i j)
  let Z (j : Fin r) := column dg τ (v j) (shift L e (hF j))
  change dot w (fun i ↦ ∑ j, Z j i) = L (matrix D τ hτ w (fun i ↦ ∑ j, z j i)) +
    (e:ℂ) * dot w (fun i ↦ ∑ j, z j i)
  rw [dot_sum w Z,matrix_sum hτ w z,dot_sum w z,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ ↦ column_shift dg hτ L e (v j) (hF j) w)

end BMSZ.Analysis.Positive.CHH
