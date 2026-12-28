import CombUnipotent.Theory.GoodIntegralOscillatorCompactLift

/-! # Recognizing a dominant highest polynomial by its weight -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Compact
open Pf

variable {n : ℕ} {x : Fin n → ℤ} {p q : Poly (Slot (Fin n))} {a : ℤ}

theorem positive_weight (h : Highest p (fun r ↦ (x r.1 : ℂ))) (hn : p ≠ 0) (i : Fin n) :
    0 ≤ x i := by
  obtain ⟨m,hm⟩ := lead Pivot hn
  have he := degree_eq hm.1 (h.weight (i,false))
  have h' : (degree m (i,false) : ℤ) = x i := by exact_mod_cast he
  exact h' ▸ Int.natCast_nonneg _

theorem canonical (h : Highest p (fun r ↦ (x r.1 : ℂ))) (hn : p ≠ 0)
    (hx : Antitone x) : ∃ q, Model q x ∧ ∃ c : ℂ, p = c • q := by
  let d := ∑ i, (x i).toNat
  have hu (i : Fin n) : (x i).toNat ≤ d :=
    Finset.single_le_sum (f := fun j ↦ (x j).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨q,hq⟩ := build hx d (fun i ↦ ⟨positive_weight h hn i,by have := hu i; omega⟩)
  exact ⟨q,hq,Skew.unique hq.highest h hq.ne⟩

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
