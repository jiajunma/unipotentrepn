import CombUnipotent.Theory.JAMSSeriesCoordinates

/-! # The ordered block expansion of the derivative -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem series_off_diagonal_slope {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (ho : SeriesBlocks cv z a b) (A : Signature.Sq (cv,z)) (hs : formSkew
    (cv,z) A) (B : ℕ → Positive.Form X.V) (n : ℕ) (ha : BlockAdjoints (fun i j ↦ d (generator i j))
    a (levelSum B n)) (hb : BlockAdjoints (fun i j ↦ d (generator i j)) b (levelSum B n)) (x : X.V)
    :
    levelSlope B n (signedAction X d A) x = levelSlope B n (∑ i, ∑ j, (unitaryColumns cv z A (a
      i) (b j) • d (generator (a i) (b j)) + conj (unitaryColumns cv z A (a i) (b j)) • d
      (generator (b j) (a i)))) x := by
  let E := fun i j ↦ d (generator i j)
  let T := unitaryColumns cv z A
  obtain ⟨hl, hr, hm⟩ := ho.2 A hs
  rw [series_signed_entries]
  change levelSlope B n (∑ i, ∑ j, T i j • E i j) x = _
  rw [series_four_sums ho (fun i j ↦ T i j • E i j)]
  rw [level_slope_add, level_slope_add,
    series_diagonal_slope B n E a ha T hl x,
    series_diagonal_slope B n E b hb T hr x, zero_add, zero_add]
  simp only [hm] <;> rfl

theorem series_standard_blocks (cv : Bool) (z : Signs) :
    SeriesBlocks cv z (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) (fun j
      : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2)) := by
  refine ⟨?_, fun A hs ↦ ⟨series_skew_first A hs, series_skew_second A hs, series_skew_mixed A hs⟩⟩
  intro M inst f
  exact series_index_sum z f

end BMSZ.Theory.Paper.JAMS
