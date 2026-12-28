import CombUnipotent.Theory.SiegelJacobiCofactor
import CombUnipotent.Theory.GoodIntegralOscillatorCompactRealization

/-! # Highest symmetric polynomials and their half-weights -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

/-- Highest polynomial of weight $2(x_1,\ldots,x_n)$. -/
structure Model (p : Poly (Slot (Fin n))) (x : Fin n → ℤ) : Prop where
  flag : Flag (minor n) n p
  raise : ∀ r t : Fin n, r ≤ t → r ≠ t → field (row r t) p = 0
  degree : ∀ r : Fin n, field (row r r) p = (2 * (x r : ℂ)) • p

theorem Model.ne (h : Model p x) : p ≠ 0 := h.flag.ne (minors n).ne

theorem Model.sym (h : Model p x) : Symmetric p := by
  obtain ⟨_,_,he⟩ := (minors n).highest h.flag le_rfl
  exact he.sym

theorem Model.highest (h : Model p x) :
    Highest p (fun r ↦ (2 * (x r : ℂ))) :=
  ⟨h.sym,fun _ _ he ↦ h.raise _ _ he.le he.ne,h.degree⟩

theorem Model.unit : Model 1 (0 : Fin n → ℤ) := by
  constructor
  · exact .unit
  · intro r t _ _
    simp [field]
  intro r
  simp [field]

theorem Model.mul (hp : Model p x) (hq : Model q y)
    (hf : Flag (minor n) n (p*q)) : Model (p*q) (x+y) := by
  refine ⟨hf,?_,?_⟩
  · intro r t he hn
    rw [field_product,hp.raise _ _ he hn,hq.raise _ _ he hn,zero_mul,mul_zero,zero_add]
  intro r
  rw [field_product,hp.degree,hq.degree,smul_mul_assoc,mul_smul_comm,Pi.add_apply,
    Int.cast_add,mul_add,add_smul]

end BMSZ.Theory.SiegelCongruence
