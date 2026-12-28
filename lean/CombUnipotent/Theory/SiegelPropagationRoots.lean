import CombUnipotent.Theory.SiegelPropagationPath

/-! # A common positive system for the two actions -/

noncomputable section

namespace BMSZ.Theory.SiegelPropagation
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}

open SiegelInvariant

def root (Q : Form (Fin m) b) (s : Bool) (i j : Fin m) :=
  if s then Q.root i j else Q.root j i

theorem root_skew (Q : Form (Fin m) b) (s : Bool) (i j : Fin m) :
    Q.sharp (root Q s i j) = -root Q s i j := by
  cases s
  · exact Q.skew j i
  exact Q.skew i j

def A (Q : Form (Fin m) b) (s : Bool) (i j : Fin m) :=
  D Q s (root Q s i j)

theorem diag (Q : Form (Fin m) b) (s : Bool) (i : Fin m) :
    A Q s i i = D Q s (Q.root i i) := by cases s <;> rfl

def Upper (s : Bool) (f : H Q → ℂ) := ∀ i j, i < j → A Q s i j f = 0

def Weight (s : Bool) (μ : Fin m → ℂ) (f : H Q → ℂ) :=
  ∀ i, A Q s i i f = μ i • f

def Peak (s : Bool) (μ : Fin m → ℂ) (f : H Q → ℂ) :=
  Weight s μ f ∧ Upper s f

theorem span (h : ∀ i j, A Q true i j f ∈ V) (hx : Q.sharp X = -X) :
    D Q true X f ∈ V := by
  have he (Y : Mat m) : D Q true (skew_map Q Y) f ∈ V := by
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add P R hp hr =>
      rw [map_add,map_add,LinearMap.add_apply]
      exact V.add_mem hp hr
    | h_std_basis i j x =>
      have hs : Matrix.single i j x = x • SiegelGenerator.unit i j := by
        simp [SiegelGenerator.unit,Matrix.smul_single]
      rw [hs,map_smul,SiegelInvariant.root,map_smul,LinearMap.smul_apply]
      exact V.smul_mem x (h i j)
  have hu : skew_map Q X = (2:ℂ) • X := by
    change X - Q.sharp X = _
    rw [hx,sub_neg_eq_add,two_smul]
  have hh := he X
  rw [hu,map_smul,LinearMap.smul_apply] at hh
  exact (V.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hh

end BMSZ.Theory.SiegelPropagation
