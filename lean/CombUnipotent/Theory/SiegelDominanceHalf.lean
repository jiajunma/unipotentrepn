import CombUnipotent.Theory.SiegelDominanceSigns

/-! # The odd orthogonal midpoint and the symplectic opposite root -/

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

variable (hm : m = SiegelBasis.degree b n)

include hm

theorem nonnegative [FiniteDimensional ℂ V] (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    (d : Differential s V) (hf : f ∈ V) (e : f ∈ Holomorphic Q)
    (hp : Peak s μ f) (hn : f ≠ 0) (hi : i.val < n) :
    0 ≤ (μ i).re := by
  cases b
  · change m = 2*n+1 at hm
    let j : Fin m := ⟨n,by omega⟩
    have hj : j.rev = j := by ext; rw [Fin.val_rev]; dsimp [j]; omega
    have hij : i < j := hi
    have hji : j ≠ i.rev := by
      intro h
      have ht := congrArg Fin.rev h
      rw [hj,Fin.rev_rev] at ht
      exact hij.ne' ht
    have he := decrease hu p d hf e hp hn hij (.inr hji)
    rw [middle p hp.1 hn hj,Complex.zero_re] at he
    exact he
  change m = 2*n at hm
  have hi' : i < i.rev := by rw [Fin.lt_def,Fin.val_rev]; omega
  have he := decrease hu p d hf e hp hn hi' (.inl rfl)
  rw [reverse p hp.1 hn,Complex.neg_re] at he
  linarith

theorem antitone [FiniteDimensional ℂ V] (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    (d : Differential s V) (hf : f ∈ V) (e : f ∈ Holomorphic Q)
    (hp : Peak s μ f) (hn : f ≠ 0) (hij : i ≤ j) (hj : j.val < n) :
    (μ j).re ≤ (μ i).re := by
  rcases hij.eq_or_lt with rfl|hi
  · exact le_rfl
  have hr : j ≠ i.rev := by
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_rev] at he
    cases b <;> simp only [SiegelBasis.degree,ite_false,ite_true,Bool.false_eq_true] at hm <;>
      omega
  exact decrease hu p d hf e hp hn hi (.inr hr)

end BMSZ.Theory.SiegelDominance
