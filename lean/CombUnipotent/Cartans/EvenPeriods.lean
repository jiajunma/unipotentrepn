import CombUnipotent.Cartans.BTable

/-! # Type D periods and the orientation of a signed identification -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum Roots
variable {T A B G : Type} {k : ℕ}

/-- Only the roots involving two coordinates remain in type D. -/
def deltaD (d : Directions T (Fin k) (Fin 0)) (i : Space T A k) : ℤ :=
  d.twiceDelta i - match i with
    | .inr (.inl j) => (d.short j).val
    | _ => 0

theorem delta_congr (d : Directions T (Fin k) (Fin 0)) (i : Space T A k) :
    Even (delta d i - deltaD d i) := by
  rcases i with t|(j|a)
  · simp [deltaD,delta]
  swap
  · simp [deltaD,delta]
  simp only [deltaD,delta]
  rw [show ∀ a b : ℤ, a+b-(a-b) = b+b from by intros; omega]
  exact Even.add_self _

theorem deltaD_split (d : Directions T (Fin k) (Fin 0)) (i : A) :
    deltaD d (inr (inr i)) = 0 := rfl

theorem periods_D [Fintype T] (x : Space T A k → Bool)
    (d : Directions T (Fin k) (Fin 0)) (z : Space T A k → ℤˣ) (n : Space T A k → ℤ) :
    Periods false (Directions.twiceWeight x z n + deltaD d) ↔ Admissible false x := by
  rw [← periods_iff false x d z n,generator_periods,generator_periods]
  have he (i : Space T A k) := (Int.even_sub.mp (delta_congr d i)).symm
  simp only [Pi.add_apply,Int.even_add,Int.even_sub,he]

/-- The physical group preserves the total sign. Orientation is measured
relative to the initial ordering of the abstract letters. -/
def orientation [Fintype T] [Fintype A] {e : B ⊕ G ≃ Space T A k}
    (v : ParameterFrame false e) : ℂ := parity v.chart

theorem orientation_cross [Fintype T] [Fintype A] [Fintype B] [Fintype G]
    {e : B ⊕ G ≃ Space T A k} (v : ParameterFrame false e) (u : Cross B G) :
    orientation (u • v) = orientation v * (parity u.1 * parity u.2) := by
  change parity (v.chart * (block e u)⁻¹) = _
  rw [map_mul,Wreath.parity_inv]
  change _ * parity (rename e (blocks u)) = _
  rw [parity_rename,blocks_parity]
  rfl

end BMSZ.Counting.CartanD
