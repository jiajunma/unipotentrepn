import CombUnipotent.Theory.SiegelColumnsFamily

/-! # Coordinate multipliers and polynomial closure -/

noncomputable section

namespace BMSZ.Theory.SiegelColumns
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
open SiegelRegular
open SiegelProper

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

variable {T : Type} {W : Submodule ℂ (T → ℂ)} {f g : T → ℂ}

def Acts (W : Submodule ℂ (T → ℂ)) (f : T → ℂ) : Prop :=
  ∀ g ∈ W, (fun t ↦ f t * g t) ∈ W

namespace Acts

theorem const (c : ℂ) : Acts W (fun _ ↦ c) :=
  fun _ h ↦ W.smul_mem c h

theorem mul (hf : Acts W f) (hg : Acts W g) : Acts W (fun t ↦ f t * g t) := by
  intro w hw
  simp only [mul_assoc]
  exact hf _ (hg _ hw)

theorem sum {ι : Type} {s : Finset ι} {f : ι → T → ℂ}
    (hf : ∀ i ∈ s, Acts W (f i)) : Acts W (fun t ↦ ∑ i ∈ s, f i t) := by
  intro w hw
  simp only [Finset.sum_mul]
  have he : (fun t ↦ ∑ i ∈ s, f i t * w t) = ∑ i ∈ s, fun t ↦ f i t * w t := by
    ext t
    rw [Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem W fun i hi ↦ hf i hi w hw

theorem prod {ι : Type} (s : Finset ι) {f : ι → T → ℂ}
    (hf : ∀ i, Acts W (f i)) : Acts W (fun t ↦ ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem det {A : T → Mat m} (h : ∀ i j, Acts W (fun t ↦ A t i j)) :
    Acts W (fun t ↦ (A t).det) := by
  simp_rw [Matrix.det_apply']
  apply sum
  intro σ _
  exact (const _).mul (prod _ (fun i ↦ h (σ i) i))

theorem word {Q : Form (Fin m) b} {W : Submodule ℂ (H Q → ℂ)}
    (h : ∀ i j, Acts W (fun Y ↦ Y.val i j)) (x : Fin n → ℕ) (N : ℕ) (r : Rows m) :
    Acts W (coefficient Q x N r) := by
  apply prod
  intro j
  apply det
  intro i k
  change Acts W (fun Y : H Q ↦ if h : k.val < m then Y.val (r j i.val) ⟨k.val,h⟩ else 0)
  by_cases hk : k.val < m
  · simp only [dite_eq_left hk]
    exact h _ _
  simp only [dite_eq_right hk]
  exact const _

end Acts

end BMSZ.Theory.SiegelColumns
