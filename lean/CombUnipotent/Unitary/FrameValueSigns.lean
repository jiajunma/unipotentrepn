import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The two signs split the residual Hermitian form. -/
theorem frame_signs (x y : V g) :
    Q g x y =
      (∑ i : Fin g.2.1, x (.inl i) * conj (y (.inl i))) -
        ∑ j : Fin g.2.2, x (.inr j) * conj (y (.inr j)) := by
  unfold Q
  rw [Fintype.sum_sum_type]
  simp only [sign, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, neg_mul,
    Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

end BMSZ.TypeA.Induction.Hermitian
