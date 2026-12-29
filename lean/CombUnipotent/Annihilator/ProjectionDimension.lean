import CombUnipotent.Annihilator.StrictVariety

/-!
# Linear projections on the actual Lie dual

The natural number d is a dimension when d is attained by a dense
projection and no larger projection is dense. This presentation agrees
with the earlier growth criterion for the two-sided quotient.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module MvPolynomial
open scoped Classical

namespace DualSpace
variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {S T : Set (Dual ℂ E)} {d k : ℕ}

def Dense (S : Set (Dual ℂ E)) (a : Fin k → E) : Prop :=
  ∀ p : MvPolynomial (Fin k) ℂ, (∀ ξ ∈ S, eval (ξ ∘ a) p = 0) → p = 0

def AtMost (S : Set (Dual ℂ E)) (d : ℕ) : Prop :=
  ∀ n, ∀ a : Fin n → E, Dense S a → n ≤ d

def Dimension (S : Set (Dual ℂ E)) (d : ℕ) : Prop :=
  AtMost S d ∧ ¬ ∃ n < d, AtMost S n

theorem Dense.mono {a : Fin k → E} (h : Dense S a) (e : S ⊆ T) : Dense T a :=
  fun p hp ↦ h p (fun ξ hξ ↦ hp ξ (e hξ))

theorem AtMost.mono (h : AtMost T d) (e : S ⊆ T) : AtMost S d :=
  fun n a ha ↦ h n a (ha.mono e)

theorem Dimension.le (h : Dimension S d) (u : AtMost S k) : d ≤ k :=
  le_of_not_gt fun l ↦ h.2 ⟨k,l,u⟩

theorem Dimension.mono (h : Dimension S d) (u : Dimension T k) (e : S ⊆ T) : d ≤ k :=
  h.le (u.1.mono e)

theorem Dimension.unique (h : Dimension S d) (u : Dimension S k) : d = k :=
  le_antisymm (h.le u.1) (u.le h.1)

end DualSpace
end BMSZ.Counting.Continuation.AV
