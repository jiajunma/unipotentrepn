import CombUnipotent.Theory.SiegelPropagationPolynomial

/-! # Weights of the paired matrix units -/

noncomputable section

namespace BMSZ.Theory.SiegelLadder
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

def w (k i : Fin m) : ℂ := (if k = i then 1 else 0) - (if k.rev = i then 1 else 0)

theorem on_left (k i j : Fin m) :
    SiegelGenerator.unit k k * SiegelGenerator.unit i j =
      (if k = i then (1:ℂ) else 0) • SiegelGenerator.unit i j := by
  by_cases h : k = i
  · rw [h,ite_eq_left rfl,one_smul,SiegelGenerator.unit,SiegelGenerator.unit,
      Matrix.single_mul_single_same,one_mul]
  rw [ite_eq_right h,zero_smul,SiegelGenerator.unit,SiegelGenerator.unit,
    Matrix.single_mul_single_of_ne _ _ _ _ h]

theorem on_right (k i j : Fin m) :
    SiegelGenerator.unit i j * SiegelGenerator.unit k k =
      (if k = j then (1:ℂ) else 0) • SiegelGenerator.unit i j := by
  by_cases h : k = j
  · rw [h,ite_eq_left rfl,one_smul,SiegelGenerator.unit,SiegelGenerator.unit,
      Matrix.single_mul_single_same,one_mul]
  rw [ite_eq_right h,zero_smul,SiegelGenerator.unit,SiegelGenerator.unit,
    Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)]

theorem action (p : Paired Q) (k i j : Fin m) :
    SiegelHighest.comm (Q.root k k) (SiegelGenerator.unit i j) =
      (w k i - w k j) • SiegelGenerator.unit i j := by
  rw [SiegelHighest.comm,Form.root,p.diagonal,sub_mul,mul_sub,
    on_left,on_left,on_right,on_right,w,w,sub_smul,sub_smul,sub_smul]

theorem projection (hx : Q.sharp X = -X) (Y : Mat m) :
    SiegelHighest.comm X (SiegelInvariant.skew_map Q Y) =
      SiegelInvariant.skew_map Q (SiegelHighest.comm X Y) := by
  simp only [SiegelHighest.comm,SiegelInvariant.skew_map,LinearMap.sub_apply,
    LinearMap.id_apply,map_sub,Q.reverse,hx,mul_sub,sub_mul,mul_neg,neg_mul]
  abel

theorem bracket_weight (p : Paired Q) (k i j : Fin m) :
    SiegelHighest.comm (Q.root k k) (Q.root i j) = (w k i - w k j) • Q.root i j := by
  rw [← SiegelInvariant.root Q i j,projection (Q.skew k k),action p,map_smul]

end BMSZ.Theory.SiegelLadder
