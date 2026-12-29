import CombUnipotent.Theory.JAMSMonomialShifts
import CombUnipotent.Theory.JAMSNormalProduct
import CombUnipotent.Theory.JAMSNormalProductProofs
import CombUnipotent.Theory.JAMSNormalProductIdentities

/-! # The half-trace shift and the quantum minors -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

variable {n : ℕ}

/-- Multiplication in slot i after differentiation in slot j. -/
def rawEntry (i j : Fin n) : Module.End ℂ (Monomials n) := raise i * lower j

/-- Both differentiation operators act before either multiplication. -/
def orderedProduct (i k j l : Fin n) : Module.End ℂ (Monomials n) :=
  raise i * raise k * (lower j * lower l)

theorem raw_product (i j k l : Fin n) :
    rawEntry i j * rawEntry k l = orderedProduct i k j l +
      if j = k then rawEntry i l else 0 :=
  normal_expansion raise lower mixed_mul i j k l

theorem raw_minor (i j k l : Fin n) :
    rawEntry i j * rawEntry k l - rawEntry i l * rawEntry k j =
      (if j = k then rawEntry i l else 0) - (if l = k then rawEntry i j else 0) :=
  minor_from_normal rawEntry orderedProduct raw_product
    (fun i k j l ↦ normal_lower_swap raise lower lower_mul i j k l) i j k l

theorem raw_bracket (i j k l : Fin n) :
    rawEntry i j * rawEntry k l - rawEntry k l * rawEntry i j =
      (if j = k then rawEntry i l else 0) - (if l = i then rawEntry k j else 0) :=
  bracket_from_normal rawEntry orderedProduct raw_product
    (fun i k j l ↦ normal_lower_swap raise lower lower_mul i j k l)
    (fun i k j l ↦ normal_upper_swap raise lower raise_mul i j k l) i j k l

/-- Matrix units act with half the trace added to the Euler operators. -/
def shiftedEntry (i j : Fin n) : Module.End ℂ (Monomials n) :=
  rawEntry i j + if i = j then (1 / 2 : ℂ) • (1 : Module.End ℂ (Monomials n)) else 0

theorem shift_central (i j : Fin n) (r : Module.End ℂ (Monomials n)) :
    (if i = j then (1 / 2 : ℂ) • (1 : Module.End ℂ (Monomials n)) else 0) * r =
      r * (if i = j then (1 / 2 : ℂ) • (1 : Module.End ℂ (Monomials n)) else 0) := by
  split_ifs <;> simp [smul_mul_assoc, mul_smul_comm]

theorem shifted_bracket (i j k l : Fin n) :
    shiftedEntry i j * shiftedEntry k l - shiftedEntry k l * shiftedEntry i j =
      (if j = k then shiftedEntry i l else 0) - (if l = i then shiftedEntry k j else 0) := by
  unfold shiftedEntry
  exact (bracket_central_add (rawEntry i j) (rawEntry k l) _ _ (shift_central i j)
    (shift_central k l)).trans ((raw_bracket i j k l).trans
      (trace_shift_cancels rawEntry ((1 / 2 : ℂ) • (1 : Module.End ℂ (Monomials n)))
        i j k l).symm)

theorem shift_remove (i j : Fin n) :
    shiftedEntry i j - (if i = j then (1 / 2 : ℂ) • (1 : Module.End ℂ (Monomials n)) else 0) =
      rawEntry i j :=
  zero_shift_entries rawEntry _ i j

theorem shifted_diagonal (i : Fin n) (b : Fin n → ℂ) :
    shiftedEntry i i (symbol b) = (b i + 1 / 2) • symbol b := by
  rw [shiftedEntry, if_pos rfl]
  exact diagonal_shift_value _ _ _ (diagonal_product step symbol raise lower
    raise_symbol lower_symbol i b)

theorem shifted_kill (i j : Fin n) (h : i ≠ j) (b : Fin n → ℂ) (hb : b j = 0) :
    shiftedEntry i j (symbol b) = 0 := by
  rw [shiftedEntry, if_neg h, add_zero, rawEntry, Module.End.mul_apply,
    lower_annihilates step symbol lower lower_symbol j b hb, map_zero]

end BMSZ.Theory.Paper.JAMS.Minimal
