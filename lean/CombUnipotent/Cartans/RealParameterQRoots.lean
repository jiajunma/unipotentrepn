import CombUnipotent.Cartans.RealParameterQCovariance

/-! # Choosing the compact sum on the actual quaternionic root generators -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ}

open RealMatrix Standard Imaginary
open CartanB.Langlands.Chamber (Plane plane direction paired two)
variable {n : ℕ} (o : I t s r ≃ Fin n) (q : SignedPerm (I t s r))
  (B : Chart t s r (Fin 0))

def pairSum (j : Fin t) : ℤ :=
  if B.data.generator (member j false false) (member j true false) ∈ B.space.k then
    (paired o q j).val else 0

def compactSum (axial : Bool) (i : Plane s r) : ℤ :=
  (if axial ∧ B.data.generator (circle i false) (circle i false) ∈ B.space.k then
    2 * (unitSign q (plane i)).val else 0) +
    ∑ j ∈ univ.erase i,
      ((if B.data.generator (circle i false) (circle j false) ∈ B.space.k then
        (direction o q true (plane i) (plane j)).val else 0) +
       (if B.data.generator (circle i false) (circle j true) ∈ B.space.k then
        (direction o q false (plane i) (plane j)).val else 0))

theorem pairSum_eq (h : B.ε * B.d = -1) (j : Fin t) :
    pairSum o q B j = (paired o q j).val :=
  ite_eq_left ((B.pair_grade j false).1.mpr h)

theorem compact_C (i : Plane s r) :
    compactSum o q (Chart.quatSympl t s r) true i = Chamber.compactC o q i := by
  let C := Chart.quatSympl t s r
  have he (j : Plane s r) (b : Bool) :
      C.data.generator (circle i false) (circle j b) ∈ C.space.k ↔ i.isRight = j.isRight := by
    rw [(C.circle_grade i j false b (.inr rfl)).1]
    simp [Chart.compactPair,C,Chart.quatSympl,Signs.qsp]
  change compactSum o q C true i = _
  rw [compactSum,Chamber.compactC]
  simp only [he,and_self,↓reduceIte]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : i.isRight = j.isRight <;> simp [two,h]

variable (p : I t s 0 ≃ Fin n) (f : SignedPerm (I t s 0))
theorem compact_D (i : Plane s 0) :
    compactSum p f (Chart.quatOrth t s) false i = CartanSp.Langlands.Chamber.compact p f i := by
  let D := Chart.quatOrth t s
  change compactSum p f D false i = _
  simp only [compactSum,Bool.false_eq_true,false_and,↓reduceIte,zero_add,
    CartanSp.Langlands.Chamber.compact]
  apply sum_congr rfl
  intro j hj
  have hn : i ≠ j := (mem_erase.mp hj).1.symm
  rw [(D.circle_grade i j false false (.inl hn)).1,
    (D.circle_grade i j false true (.inl hn)).1]
  norm_num [Chart.compactPair,D,Chart.quatOrth,Signs.qso]

end BMSZ.Counting.CartanQ.Langlands
