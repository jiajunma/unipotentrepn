import CombUnipotent.Theory.JAMSExponentShift
import CombUnipotent.Theory.JAMSExponentShiftProofs
import CombUnipotent.Theory.JAMSExponentShiftIdentities

/-! # Complex exponents and the formal Weyl operators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

variable {n : ℕ}

/-- Formal symbols indexed by all complex exponent vectors. No analytic
choice of a complex power enters this space. -/
abbrev Monomials (n : ℕ) := (Fin n → ℂ) →₀ ℂ

def symbol (b : Fin n → ℂ) : Monomials n := Finsupp.single b 1

def step (i : Fin n) : Fin n → ℂ := Pi.single i 1

def raise (i : Fin n) : Module.End ℂ (Monomials n) :=
  Finsupp.linearCombination ℂ (fun b ↦ symbol (b + step i))

def lower (i : Fin n) : Module.End ℂ (Monomials n) :=
  Finsupp.linearCombination ℂ (fun b ↦ b i • symbol (b - step i))

theorem raise_symbol (i : Fin n) (b : Fin n → ℂ) :
    raise i (symbol b) = symbol (b + step i) :=
  basis_apply (fun b ↦ symbol (b + step i)) b

theorem lower_symbol (i : Fin n) (b : Fin n → ℂ) :
    lower i (symbol b) = b i • symbol (b - step i) :=
  basis_apply (V := Monomials n) (fun b : Fin n → ℂ ↦ b i • symbol (b - step i)) b

theorem raise_mul (i j : Fin n) : raise i * raise j = raise j * raise i := by
  apply basis_ext
  exact raise_commute step symbol raise raise_symbol i j

theorem lower_mul (i j : Fin n) : lower i * lower j = lower j * lower i := by
  apply basis_ext
  exact lower_commute step exponent_delta symbol lower lower_symbol i j

theorem mixed_mul (j i : Fin n) :
    lower j * raise i = raise i * lower j + if j = i then 1 else 0 := by
  apply basis_ext
  intro b
  have h := lower_raise step exponent_delta symbol raise lower raise_symbol lower_symbol i j b
  change lower j (raise i (symbol b)) =
    raise i (lower j (symbol b)) +
      ((if j = i then 1 else 0 : Module.End ℂ (Monomials n)) (symbol b))
  split_ifs at h ⊢ <;> exact h

end BMSZ.Theory.Paper.JAMS.Minimal
