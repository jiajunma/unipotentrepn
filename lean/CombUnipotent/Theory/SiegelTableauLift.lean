import CombUnipotent.Theory.SiegelTableauExpand

/-! # Holomorphic row selections of a leading minor -/

noncomputable section

namespace BMSZ.Theory.SiegelTableau
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder
open SiegelColumns SiegelMinor

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}
variable {x : Fin n → ℕ} {r N : ℕ}

open SiegelPrincipalWord

def select (t : ℕ → Fin m) : End ℂ (Mat m) where
  toFun Z := Matrix.of fun i j ↦ Z (t i.val) j
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

theorem select_mul (t : ℕ → Fin m) (X Z : Mat m) :
    select t (Z*X) = select t Z * X := by
  ext i j
  change (Z * X) _ _ = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rfl

theorem select_one (hm : 0 < m) (j : ℕ) (Z : Mat m) :
    select (SiegelPrincipalWord.rows hm j) Z = Z := by
  ext i k
  change Z (SiegelPrincipalWord.rows hm j i.val) k = _
  rw [SiegelPrincipalWord.rows,dite_eq_left i.isLt]

theorem block (h : r ≤ m) (t : ℕ → Fin m) (Y : H Q) :
    corner h (select t Y.val) = SiegelMinor.block (SiegelColumns.extend Y) r t := by
  ext i j
  have he := j.isLt.trans_le h
  change Y.val (t i.val) _ = SiegelColumns.extend Y (t i.val) j.val
  rw [SiegelColumns.extend,Matrix.of_apply,dite_eq_left he]
  rfl

def lifted (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) (T : Rows m) (Z : Mat m) :=
  ∏ j ∈ Finset.range N, (corner ((bound x j).trans h) (select (T j) Z)).det

theorem smooth (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) (T : Rows m) :
    ContDiff ℂ ∞ (lifted h x N T) :=
  SiegelPrincipalWord.finite _ _ fun j ↦ (analytic ((bound x j).trans h)).comp
    (LinearMap.toContinuousLinearMap (select (T j))).contDiff

theorem extends_coeff (Q : Form (Fin m) b) (h : n ≤ m) (x : Fin n → ℕ)
    (N : ℕ) (T : Rows m) :
    Extends (SiegelColumns.coefficient Q x N T) (lifted h x N T) := by
  refine ⟨smooth h x N T,fun Y ↦ ?_⟩
  simp only [lifted,SiegelColumns.coefficient,SiegelMinor.word,minor,block]

end BMSZ.Theory.SiegelTableau
