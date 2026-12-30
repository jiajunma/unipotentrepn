import CombUnipotent.AC.HomPivot
import CombUnipotent.AC.HomDegrees
import CombUnipotent.AC.HomHeight

/-!
# The diagonal of a joint highest polynomial

In AH5 count the letters on the rectangular diagonal. Each raising
direction has a unique term which can add a letter there. Apply the
leading coefficient calculation for the Fischer model to that term.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical ComplexConjugate

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- The two lines have the same spectator index. -/
def direction (u v : α → ι) (p : Poly ι) : Poly ι :=
  ∑ a, pderiv (v a) p * X (u a)

theorem direction_transpose (u v : α → ι) (p q : Poly ι) :
    pairing (direction u v p) q = pairing p (direction v u q) := by
  simp only [direction,sum_left,sum_right,transpose,adjoint]

omit [Fintype ι] in
theorem direction_coeff (u : α → ι) (p : Poly ι) (m : ι →₀ ℕ) :
    (direction u u p).coeff m = p.coeff m * ↑(∑ a, m (u a)) := by
  simp only [direction,coeff_sum,Skew.euler,Nat.cast_sum,Finset.mul_sum]

omit [Fintype ι] in
theorem direction_weight {u : α → ι} {p : Poly ι} {m : ι →₀ ℕ} {c : ℂ}
    (hm : p.coeff m ≠ 0) (he : direction u u p = c • p) :
    (↑(∑ a, m (u a)) : ℂ) = c := by
  have ht := congrArg (fun v : Poly ι ↦ v.coeff m) he
  change (direction u u p).coeff m = (c • p).coeff m at ht
  rw [direction_coeff,smul_eq_C_mul,coeff_C_mul,mul_comm c] at ht
  exact mul_left_cancel₀ hm ht

variable {N n : ℕ}

abbrev rowLine (i : Fin N) (a : Fin n) := (i,a)
abbrev colLine (a : Fin n) (i : Fin N) := (i,a)

def onDiagonal (x : Fin N × Fin n) : Prop := x.1.val = x.2.val

theorem leading_diagonal {p : Poly (Fin N × Fin n)}
    (hr : ∀ i j : Fin N, i < j → direction (rowLine i) (rowLine j) p = 0)
    (hc : ∀ a b : Fin n, a < b → direction (colLine a) (colLine b) p = 0)
    {m : (Fin N × Fin n) →₀ ℕ} (hm : Skew.Lead onDiagonal p m)
    (j : Fin N) (b : Fin n) (he : j.val ≠ b.val) : m (j,b) = 0 := by
  rcases lt_or_gt_of_ne he with h|h
  · let a : Fin n := ⟨j.val, h.trans b.isLt⟩
    exact pivot_exclusion hm (colLine a) (colLine b) j rfl he
      (fun i hi e ↦ hi (Fin.ext e)) (hc a b h)
  let i : Fin N := ⟨b.val, h.trans j.isLt⟩
  exact pivot_exclusion hm (rowLine i) (rowLine j) b rfl he
    (fun a ha e ↦ ha (Fin.ext (Eq.symm e))) (hr i j h)

theorem leading_weights (hn : n ≤ N) {p : Poly (Fin N × Fin n)} (hp : p ≠ 0)
    (hr : ∀ i j : Fin N, i < j → direction (rowLine i) (rowLine j) p = 0)
    (hc : ∀ a b : Fin n, a < b → direction (colLine a) (colLine b) p = 0)
    {r : Fin N → ℂ} {c : Fin n → ℂ}
    (dr : ∀ i, direction (rowLine i) (rowLine i) p = r i • p)
    (dc : ∀ a, direction (colLine a) (colLine a) p = c a • p) :
    (∀ a, r (a.castLE hn) = c a) ∧ (∀ i, n ≤ i.val → r i = 0) := by
  obtain ⟨m,hm⟩ := Skew.lead onDiagonal hp
  have hd := leading_diagonal hr hc hm
  constructor
  · intro a
    rw [← direction_weight hm.1 (dr (a.castLE hn)),← direction_weight hm.1 (dc a)]
    exact congrArg Nat.cast (matching_degrees hn m hd a)
  intro i hi
  rw [← direction_weight hm.1 (dr i),Finset.sum_eq_zero, Nat.cast_zero]
  intro a _
  exact hd i a (ne_of_gt (a.isLt.trans_le hi))

end BMSZ.AC.TypeA
