import CombUnipotent.Theory.SiegelPrincipalWordTrace

/-! # Upper triangular highest-vector identities in all ranks -/

noncomputable section

namespace BMSZ.Theory.SiegelPrincipalWord
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

variable (u : Paired Q)
include u

theorem zero (i j a c : Fin m) (hi : i ≤ j)
    (h₁ : c ≤ a) (h₂ : i < j ∨ c < a) : Q.root i j a c = 0 := by
  have he : ¬(i = a ∧ j = c) := by
    rintro ⟨rfl,rfl⟩
    exact h₂.elim (not_lt_of_ge h₁) (not_lt_of_ge hi)
  have he' : ¬(j.rev = a ∧ i.rev = c) := by
    rintro ⟨rfl,rfl⟩
    simp only [Fin.le_def,Fin.lt_def,Fin.val_rev] at hi h₁ h₂
    omega
  change (SiegelGenerator.unit i j - Q.sharp (SiegelGenerator.unit i j)) a c = _
  rw [u.transpose,Matrix.sub_apply,Matrix.smul_apply]
  simp only [SiegelGenerator.unit,Matrix.single_apply,ite_eq_right he,ite_eq_right he',smul_zero,
    sub_zero]

theorem upper (h : i ≤ j) : Upper (Q.root i j) :=
  fun a c h₁ ↦ zero u i j a c h h₁.le (.inr h₁)

theorem drop (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) (hi : i < j) :
    traceSum h x N (Q.root i j) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  intro r _
  exact zero u i j _ _ hi.le le_rfl (.inl hi)

theorem raising (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) (hi : i < j) (Z : Mat m) :
    SiegelJet.right (Q.root i j) (polynomial h x N) Z = 0 := by
  rw [derivative _ _ _ _ (upper u hi.le),drop u h x N hi,zero_mul]

theorem torus (h : n ≤ m) (hx : Antitone x) (hb : ∀ i, x i ≤ N) (i : Fin m) (Z : Mat m) :
    SiegelJet.right (Q.root i i) (polynomial h x N) Z = weight x i * polynomial h x N Z := by
  rw [derivative _ _ _ _ (upper u le_rfl),diagonal h hx hb u]

end BMSZ.Theory.SiegelPrincipalWord
