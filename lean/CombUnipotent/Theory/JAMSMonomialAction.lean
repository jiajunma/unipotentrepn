import CombUnipotent.Theory.JAMSMonomialBracket
import CombUnipotent.Theory.JAMSMonomialExpansion
import CombUnipotent.Theory.JAMSMonomialExpansionProofs
import CombUnipotent.Theory.JAMSMonomialExpansionIdentities
import CombUnipotent.Theory.JAMSQuadratic

/-! # A representation of the full linear enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Quadratic UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

def monomialLinear (n : ℕ) : Family.linear.Lie n →ₗ[ℂ] Module.End ℂ (Monomials n) where
  toFun x := ∑ i, ∑ j, x.val i j • shiftedEntry i j
  map_add' x y := entry_linear_add shiftedEntry x.val y.val
  map_smul' c x := entry_linear_smul shiftedEntry x.val c

theorem monomial_entry (i j : Fin n) :
    monomialLinear n (entry i j) = shiftedEntry i j :=
  entry_linear_single shiftedEntry i j

theorem monomial_entry_bracket (i j k l : Fin n) :
    monomialLinear n ⁅entry i j, entry k l⁆ =
      ⁅monomialLinear n (entry i j), monomialLinear n (entry k l)⁆ := by
  rw [entry_bracket, map_sub, monomial_entry, monomial_entry]
  change _ = shiftedEntry i j * shiftedEntry k l - shiftedEntry k l * shiftedEntry i j
  rw [shifted_bracket]
  split_ifs <;> simp only [map_zero, monomial_entry]

theorem monomial_bracket (x y : Family.linear.Lie n) :
    monomialLinear n ⁅x, y⁆ = ⁅monomialLinear n x, monomialLinear n y⁆ := by
  have h := bracket_on_expansions (n := n) (L := Family.linear.Lie n)
    (M := Module.End ℂ (Monomials n)) (monomialLinear n) entry
    (monomial_entry_bracket (n := n)) (fun i j ↦ x.val i j) (fun i j ↦ y.val i j)
  rw [lie_expansion, lie_expansion] at h
  exact h

def monomialLie (n : ℕ) : Family.linear.Lie n →ₗ⁅ℂ⁆ Module.End ℂ (Monomials n) :=
  { monomialLinear n with map_lie' := fun {x y} ↦ monomial_bracket x y }

/-- Half-trace shifted formal differential operators on all complex exponents. -/
def monomialAction (n : ℕ) : Family.linear.U n →ₐ[ℂ] Module.End ℂ (Monomials n) :=
  UniversalEnvelopingAlgebra.lift ℂ (monomialLie n)

theorem monomial_generator (i j : Fin n) :
    monomialAction n (generator i j) = shiftedEntry i j := by
  rw [monomialAction, generator, lift_ι_apply]
  exact monomial_entry i j

theorem monomial_symbol (i j : Fin n) (b : Fin n → ℂ) :
    monomialAction n (generator i j) (symbol b) =
      b j • symbol (b + step i - step j) +
        if i = j then (1 / 2 : ℂ) • symbol b else 0 := by
  rw [monomial_generator, shiftedEntry, rawEntry, LinearMap.add_apply, Module.End.mul_apply,
    lower_symbol, map_smul, raise_symbol, sub_add_eq_add_sub]
  split_ifs <;> rfl

/-- The rank one generators before the scalar shift. -/
def unshiftedGenerator (i j : Fin n) : Family.linear.U n :=
  generator i j - if i = j then (1 / 2 : ℂ) • (1 : Family.linear.U n) else 0

theorem unshifted_action (i j : Fin n) :
    monomialAction n (unshiftedGenerator i j) = rawEntry i j := by
  rw [unshiftedGenerator, map_sub, monomial_generator, ← shift_remove i j]
  split_ifs <;> simp only [map_smul, map_one, map_zero]

theorem monomial_minor (i j k l : Fin n) :
    let T := fun a b : Fin n ↦ monomialAction n (unshiftedGenerator a b)
    T i j * T k l - T i l * T k j =
      (if j = k then T i l else 0) - (if l = k then T i j else 0) := by
  simp only [unshifted_action]
  exact raw_minor i j k l

/-- The correction terms belong to the relation in the enveloping algebra. -/
def minorRelation (i j k l : Fin n) : Family.linear.U n :=
  unshiftedGenerator i j * unshiftedGenerator k l -
    unshiftedGenerator i l * unshiftedGenerator k j -
    ((if j = k then unshiftedGenerator i l else 0) -
      (if l = k then unshiftedGenerator i j else 0))

theorem relation_zero (i j k l : Fin n) :
    monomialAction n (minorRelation i j k l) = 0 := by
  rw [minorRelation, map_sub, map_sub, map_mul, map_mul, map_sub, sub_eq_zero]
  have h := monomial_minor i j k l
  dsimp only at h
  split_ifs at h ⊢ <;> simpa only [map_zero] using h

end BMSZ.Theory.Paper.JAMS.Minimal
