import CombUnipotent.Analysis.PositiveForm
import CombUnipotent.Theory.JAMSBlockCasimir
import CombUnipotent.Theory.JAMSBlockEstimates
import CombUnipotent.Theory.JAMSBlockEstimatesProofs
import CombUnipotent.Theory.JAMSBlockEstimatesIdentities
import CombUnipotent.Theory.JAMSBlockShifts
import CombUnipotent.Theory.JAMSBlockShiftsProofs
import CombUnipotent.Theory.JAMSBlockShiftsIdentities
import CombUnipotent.Theory.JAMSWeightDescent
import CombUnipotent.Theory.JAMSWeightDescentProofs
import CombUnipotent.Theory.JAMSWeightDescentIdentities

/-! # The gap for dual weights of complementary compact blocks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis Minimal

variable {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n}

/-- Compact adjoints of the entries within one block. -/
def BlockAdjoints (E : Fin n → Fin n → Module.End ℂ V) (a : Fin p → Fin n)
    (B : Positive.Form V) : Prop :=
  ∀ i j v w, B (E (a i) (a j) v) w = B v (E (a j) (a i) w)

/-- One nonzero vector of positive norm suffices in this estimate. -/
theorem trace_norm_bound (B : Positive.Form V) (hp : ∀ v, Positive.Nonnegative (B v v))
    (A : Fin p → Fin p → Module.End ℂ V) (x : V) :
    (B ((∑ i, A i i) x) ((∑ i, A i i) x)).re ≤
      (p : ℝ) * ∑ i, ∑ j, (B (A j i x) (A j i x)).re := by
  let v (i : Fin p) := A i i x
  have h := sum_difference_inequality (fun i j ↦ (B (v i) (v j)).re)
    (fun i j ↦ difference_inequality B (fun y ↦ (hp y).1) (v i) (v j))
  rw [Fintype.card_fin] at h
  rw [LinearMap.sum_apply, sum_form_expansion]
  exact h.trans (mul_le_mul_of_nonneg_left
    (nonnegative_diagonal_le (fun i j ↦ (B (A j i x) (A j i x)).re)
      (fun i j ↦ (hp _).1)) (Nat.cast_nonneg _))

theorem one_block_bound (hm : Minors (unshift E)) (ha : Function.Injective a)
    (hsize : 2 ≤ p) (B : Positive.Form V) (hp : ∀ v, Positive.Nonnegative (B v v))
    (had : BlockAdjoints E a B) {r : ℝ}
    (hr : ∀ x y, B x (blockSum E a y) = (r : ℂ) * B x y)
    {x : V} (hx : 0 < (B x x).re) : (p : ℝ) / 2 ≤ |r| := by
  let A := fun i j ↦ E (a i) (a j)
  have h := trace_norm_bound B hp A x
  have hd : ∀ v w, B (blockSum E a v) w = B v (blockSum E a w) :=
    trace_adjoint B (fun i ↦ A i i) (fun i ↦ had i i)
  have hc : (∑ i, ∑ j, A i j * A j i) =
      blockSum E a * blockSum E a - ((p : ℂ) * (p - 1 : ℂ) / 4) • 1 := by
    simpa only [Fintype.card_fin] using block_casimir hm a ha
  change (B (blockSum E a x) (blockSum E a x)).re ≤ _ at h
  rw [trace_weight_square B _ r hr hd, adjoint_square_sum B A had, hc,
    block_weight_square B _ r hr] at h
  exact casimir_interval _ _ _ (by exact_mod_cast (show 1 < p by omega)) hx h

theorem block_weight_gap (hn : 3 ≤ p + q) (ha : Function.Injective a)
    (hb : Function.Injective b) (ht : blockSum E b = -blockSum E a)
    (hm : Minors (unshift E)) (B : Positive.Form V)
    (hp : ∀ v, Positive.Nonnegative (B v v)) (hx : ∃ x, 0 < (B x x).re)
    (had : BlockAdjoints E a B) (hbd : BlockAdjoints E b B) {r : ℝ}
    (hr : ∀ x y, B x (blockSum E a y) = (r : ℂ) * B x y) :
    ((max p q : ℕ) : ℝ) / 2 ≤ |r| := by
  obtain ⟨x, hx⟩ := hx
  refine choose_large_weight hn (fun h ↦ one_block_bound hm ha h B hp had hr hx) ?_
  intro h
  refine one_block_bound hm hb h B hp hbd ?_ hx
  rw [ht]
  exact opposite_form_weight B _ _ hr

end BMSZ.Theory.Paper.JAMS
