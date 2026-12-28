import CombUnipotent.Theory.SiegelDominanceHalf

/-! # Integral diagonal weights of the coordinate functions -/

noncomputable section

namespace BMSZ.Theory.SiegelDominance
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

/-- A single integral character of the diagonal generator. -/
def Pure (k : Fin m) (f : H Q → ℂ) : Prop :=
  f ∈ Holomorphic Q ∧ ∃ c : ℤ, A Q true k k f = (c:ℂ) • f

inductive Pieces (k : Fin m) : (H Q → ℂ) → Prop
  | single {f : H Q → ℂ} (hf : Pure k f) : Pieces k f
  | add {f g : H Q → ℂ} (hf : Pieces k f) (hg : Pieces k g) : Pieces k (f + g)

theorem mul_single (X : Mat m) (i j k : Fin m) :
    (X * SiegelGenerator.unit k k) i j = (if k = j then (1:ℂ) else 0) * X i j := by
  by_cases he : k = j
  · subst k
    rw [SiegelGenerator.unit,Matrix.mul_single_apply_same,ite_eq_left rfl,one_mul,mul_one]
  rw [SiegelGenerator.unit,Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm he),
    ite_eq_right he,zero_mul]

theorem value (p : Paired Q) (X : Mat m) (i j k : Fin m) :
    (X * Q.root k k) i j = w k j * X i j := by
  rw [Form.root,p.diagonal,mul_sub,Matrix.sub_apply,mul_single,mul_single,w,sub_mul]

theorem Pure.coordinate (hu : Q.Jᴴ = Q.T) (p : Paired Q) (k i j : Fin m) :
    Pure k (fun Y : H Q ↦ Y.val i j) := by
  let t := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have ht : Extends (fun Y : H Q ↦ Y.val i j) t := ⟨t.contDiff,fun _ ↦ rfl⟩
  refine ⟨ht.mem,(if k = j then 1 else 0) - (if k.rev = j then 1 else 0),?_⟩
  ext Y
  rw [diag,← (applies hu true (Q.skew k k) ht).eqn,δ,t.fderiv]
  change (Y.val * Q.root k k) i j = (_:ℂ) * Y.val i j
  rw [value p]
  simp [w]

theorem Pure.constant (hu : Q.Jᴴ = Q.T) (k : Fin m) (c : ℂ) :
    Pure k (fun _ : H Q ↦ c) := by
  have ht : Extends (fun _ : H Q ↦ c) (Function.const (Mat m) c) :=
    ⟨contDiff_const,fun _ ↦ rfl⟩
  refine ⟨ht.mem,0,?_⟩
  ext Y
  rw [diag,← (applies hu true (Q.skew k k) ht).eqn,δ,fderiv_const,Int.cast_zero,zero_smul]
  rfl

end BMSZ.Theory.SiegelDominance
