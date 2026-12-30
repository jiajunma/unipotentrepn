import CombUnipotent.Theory.JAMSSeriesMatrix
import CombUnipotent.Theory.JAMSSeriesBoundary

/-! # The boundary of the ordered ladder -/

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

theorem series_block_slope {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin
    (z.1+z.2)} (ho : SeriesBlocks cv z a b) (B : ℕ → Positive.Form X.V) (hl : ∀ n, LadderLevel (fun
    i j ↦ d (generator i j)) a b n (B n)) (A : Signature.Sq (cv,z)) (hs : formSkew (cv,z) A) (n :
    ℕ) (x : X.V) :
    levelSlope B n (signedAction X d A) x = levelSlope B n (∑ i, ∑ j, (unitaryColumns cv z A (a
      i) (b j) • d (generator (a i) (b j)) + conj (unitaryColumns cv z A (a i) (b j)) • d
      (generator (b j) (a i)))) x := by
  obtain ⟨ha, hb⟩ := series_line_adjoint_left (fun i j ↦ d (generator i j)) a b B hl n
  exact series_off_diagonal_slope (X := X) (d := d) ho A hs B n ha hb x

theorem series_last_two_levels {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (B : Positive.Form X.V) (hl : ∀ n, LadderLevel (fun i j ↦ d (generator i
    j)) a b n ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n)) (A : Signature.Sq (cv,z))
    {M : ℝ} (hM : 0 ≤ M) (hs : (∀ (n : ℕ) (x : X.V), |levelSlope (ladderForm (fun i j ↦ d
    (generator (b j) (a i))) B) n (signedAction X d A) x| ≤ 2*M*((p:ℝ)*(q:ℝ)*((ladderForm (fun i j
    ↦ d (generator (b j) (a i))) B) n x x).re + ∑ i, ∑ j, ((ladderForm (fun i j ↦ d (generator (b
    j) (a i))) B) n (d (generator (b j) (a i)) x) (d (generator (b j) (a i)) x)).re))) (n : ℕ) (x :
    X.V) :
    |levelSlope (ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n (signedAction X d A) x| ≤
      (2*M*((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2)) * (((n:ℝ)+1)^2 * (((ladderForm (fun i j ↦ d
      (generator (b j) (a i))) B) n x x).re + ((ladderForm (fun i j ↦ d (generator (b j) (a i)))
      B) (n+1) x x).re)) := by
  exact (hs n x).trans (series_successor_estimate (fun i j ↦ d (generator (b j) (a i))) B (fun k ↦ (hl k).2.1) n hM x)

theorem series_mixed_slope {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin
    (z.1+z.2)} (B : ℕ → Positive.Form X.V) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (h0 : ∀ i j
    x y, B 0 x (d (generator (a i) (b j)) y) = 0) (hr : ∀ (n : ℕ) i j x y, B (n+1) (d (generator (a
    i) (b j)) x) y = -B n x (d (generator (b j) (a i)) y)) (hlf : ∀ (n : ℕ) i j x y, B (n+1) x (d
    (generator (a i) (b j)) y) = -B n (d (generator (b j) (a i)) x) y) (A : Signature.Sq (cv,z)) {M
    : ℝ} (hM : 0 ≤ M) (ha : (∀ i j, ‖unitaryColumns cv z A i j‖ ≤ M)) (n : ℕ) (x : X.V) :
    |levelSlope B n (∑ i, ∑ j, (unitaryColumns cv z A (a i) (b j) • d (generator (a i) (b j)) +
      conj (unitaryColumns cv z A (a i) (b j)) • d (generator (b j) (a i)))) x| ≤
      2*M*((p:ℝ)*(q:ℝ)*(B n x x).re + ∑ i, ∑ j, (B n (d (generator (b j) (a i)) x) (d (generator
      (b j) (a i)) x)).re) := by
  let T := fun i j ↦ unitaryColumns cv z A (a i) (b j) • d (generator (a i) (b j)) + conj (unitaryColumns cv z A (a i) (b j)) • d (generator (b j) (a i))
  refine series_cross_collect B n (fun i j ↦ d (generator (b j) (a i))) T hM x ?_
  intro i j
  exact series_cross_bound B hp (d (generator (a i) (b j))) (d (generator (b j) (a i)))
    (h0 i j) (fun k ↦ hr k i j) (fun k ↦ hlf k i j) n hM
    (unitaryColumns cv z A (a i) (b j)) (ha _ _) x

theorem series_reversed_order (cv : Bool) (z : Signs) :
    SeriesBlocks cv z (fun j : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2)) (fun i
      : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) := by
  exact series_reverse_blocks (series_standard_blocks cv z)

end BMSZ.Theory.Paper.JAMS
