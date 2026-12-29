import CombUnipotent.Symmetric.MarkedRelabel
import CombUnipotent.Symmetric.MarkedCrossWeight

/-! # Change of line labels in the positive imaginary root sum of Counting (4.2) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open scoped Classical

variable {n : ℕ}

/-- Only compactness on the positive imaginary roots enters the shift. -/
def SameCompact (x : Marked n) (u : Bool) (a σ : S n) (C D : Fin n → Fin n → Prop) :=
  ∀ i j, x.positive u a i j → (D (σ i) (σ j) ↔ C i j)

namespace Matches

variable {x y : Marked n} {σ a b : S n} (hp : x.Matches y σ) {u : Bool}
  {C D : Fin n → Fin n → Prop}

include hp

theorem fixed_iff (i : Fin n) : y.partner (σ i) = σ i ↔ x.partner i = i := by
  rw [hp, σ.injective.eq_iff]

theorem imaginary_iff (u : Bool) (i j : Fin n) :
    y.imaginary u (σ i) (σ j) ↔ x.imaginary u i j := by
  cases u
  · rw [linear_iff, linear_iff, hp, σ.injective.eq_iff, Ne, Ne, σ.injective.eq_iff]
  · rw [unitary_iff, unitary_iff, hp.fixed_iff, hp.fixed_iff, Ne, Ne, σ.injective.eq_iff]

theorem positive_iff (ho : b * σ = a) (u : Bool) (i j : Fin n) :
    y.positive u b (σ i) (σ j) ↔ x.positive u a i j := by
  rw [positive, positive, hp.imaginary_iff, ← ho]
  rfl

theorem rootCoeff (ho : b * σ = a) (hc : x.SameCompact u a σ C D) (i j : Fin n) :
    y.rootCoeff u b D (σ i) (σ j) = x.rootCoeff u a C i j := by
  simp only [Marked.rootCoeff, hp.positive_iff ho]
  by_cases h : x.positive u a i j
  · simp [h, hc i j h]
  · simp [h]

theorem delta2 (ho : b * σ = a) (hc : x.SameCompact u a σ C D) (i : Fin n) :
    y.delta2 u b D (σ i) = x.delta2 u a C i := by
  rw [delta2_sum, ← Equiv.sum_comp σ, delta2_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [contribution, contribution, hp.rootCoeff ho hc, hp.rootCoeff ho hc]

theorem baseWeight (ho : b * σ = a) (hc : x.SameCompact u a σ C D) (w : Fin n → ℤ) :
    arrange σ (y.baseWeight u D w b) = x.baseWeight u C w a := by
  funext i
  change y.baseWeight u D w b (σ i) = _
  rw [base_apply, base_apply, hp.delta2 ho hc, ← ho]
  rfl

theorem actualWeight (ho : b * σ = a) (hc : x.SameCompact u a σ C D) (w ν : Fin n → ℤ) :
    arrange σ (y.actualWeight u D w b ν) = x.actualWeight u C w a ν := by
  funext i
  change y.actualWeight u D w b ν (σ i) = _
  rw [actual_apply, actual_apply, hp.delta2 ho hc, ← ho]
  rfl

end Matches
end BMSZ.Counting.Symmetric.Marked
