import CombUnipotent.Theory.GoodIntegralOscillatorCompactRealization

/-! # Polynomial highest vectors for arbitrary integral weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Compact
open Pf

variable {n : ℕ} {x : Fin n → ℤ} {p q : Poly (Slot (Fin n))} {a : ℤ}

theorem shifted (h : Model p (liftWeight x a)) :
    Model (principalPfaffian n n * p) (liftWeight x (a+1)) := by
  have he : liftWeight x (a+1) = column n n + liftWeight x a := by
    funext i
    simp only [liftWeight,Pi.add_apply,column,ite_eq_left i.isLt]
    omega
  rw [he]
  exact h.extend le_rfl

theorem representative (h : Antitone x) : ∃ a p, Model p (liftWeight x a) := by
  let a : ℤ := ∑ i, |x i|
  have ha (i : Fin n) : |x i| ≤ a :=
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have ht : Antitone (liftWeight x a) := fun _ _ he ↦ add_le_add_left (h he) a
  refine ⟨a,build ht (2*a).toNat (fun i ↦ ?_)⟩
  have h₁ := (abs_le.mp (ha i)).1
  have h₂ := (abs_le.mp (ha i)).2
  rw [liftWeight]
  omega

theorem proportional (hp : Model p x) (hq : Model q x) : ∃ c : ℂ, q = c • p :=
  Skew.unique hp.highest hq.highest hp.ne

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
