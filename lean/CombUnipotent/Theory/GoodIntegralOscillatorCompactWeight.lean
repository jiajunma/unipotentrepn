import CombUnipotent.Theory.GoodIntegralOscillatorPfDerivative

/-! # Compact polynomial vectors with repeated unitary weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

/-- Highest polynomial of weight $(x_1,x_1,\ldots,x_n,x_n)$. -/
structure Model (p : Poly (Slot (Fin n))) (x : Fin n → ℤ) : Prop where
  flag : Flag (principalPfaffian n) n p
  raise : ∀ r t : Point (Fin n), r.1 ≤ t.1 → r ≠ t → field (row r t) p = 0
  degree : ∀ r : Point (Fin n), field (row r r) p = (x r.1 : ℂ) • p

theorem Model.ne (h : Model p x) : p ≠ 0 := h.flag.ne (minors n).ne

theorem Model.skew (h : Model p x) : Alternating p := by
  obtain ⟨_,_,he⟩ := (minors n).highest h.flag le_rfl
  exact he.skew

theorem Model.highest (h : Model p x) :
    Highest p (fun r ↦ (x r.1 : ℂ)) :=
  ⟨h.skew,fun _ _ he ↦ h.raise _ _ he.le (fun e ↦ he.ne (congrArg Prod.fst e)),h.degree⟩

theorem Model.unit : Model 1 (0 : Fin n → ℤ) := by
  constructor
  · exact .unit
  · intro r t _ _
    simp [field]
  intro r
  simp [field]

theorem Model.mul (hp : Model p x) (hq : Model q y)
    (hf : Flag (principalPfaffian n) n (p*q)) : Model (p*q) (x+y) := by
  refine ⟨hf,?_,?_⟩
  · intro r t he hn
    rw [field_product,hp.raise _ _ he hn,hq.raise _ _ he hn,zero_mul,mul_zero,zero_add]
  intro r
  rw [field_product,hp.degree,hq.degree,smul_mul_assoc,mul_smul_comm,Pi.add_apply,
    Int.cast_add,add_smul]

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
