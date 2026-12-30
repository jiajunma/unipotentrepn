import CombUnipotent.AC.HomSubstitution
import Mathlib.Algebra.MvPolynomial.Monad

/-! # The substitution polynomial of AH5 in the original variable order -/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock MvPolynomial

variable {n N : ℕ}

def downPolynomial (n : ℕ) : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i ↦ if hi : i.val < n then -X ⟨i.val,hi⟩ else C (rhoTail N n i.val)

theorem down_aeval (f : MvPolynomial (Fin N) ℂ) (s : Fin n → ℂ) :
    aeval s (downPolynomial n f) = aeval (downward N s) f := by
  rw [downPolynomial,comp_aeval_apply]
  congr 2
  funext i
  unfold downward
  split <;> simp

theorem central_polynomial_downward (hn : n ≤ N) (x : Center N) (f : MvPolynomial (Fin N) ℂ)
    (hx : ∀ l : Fin N → ℂ, charAt l x = aeval l f) :
    ∃! z : Center n, ∀ s : Fin n → ℂ, charAt s z = aeval s (downPolynomial n f) := by
  simp only [down_aeval,← hx]
  exact unique_downward hn x

theorem hom_polynomial_image {E V : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup V] [Module ℂ V] {H : ClassicalSpace E}
    (b : Darboux H (Fin N × Fin n)) {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)
    (hn : n ≤ N) (x : Center N) (z : Center n) (f : MvPolynomial (Fin N) ℂ)
    (hx : ∀ l : Fin N → ℂ, charAt l x = aeval l f)
    (hz : ∀ s : Fin n → ℂ, charAt s z = aeval s (downPolynomial n f)) :
    leftAct b h x.val = rightAct b h z.val := by
  apply hom_downward b h hn
  intro s
  rw [hz,down_aeval,hx]

end BMSZ.AC.TypeA
