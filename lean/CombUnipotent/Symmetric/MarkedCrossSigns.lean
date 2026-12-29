import CombUnipotent.Symmetric.MarkedCrossOrdinary
import CombUnipotent.Symmetric.MarkedSignAt

/-!
# Split signs in the cross action

Read the characters at the common constant doubled weight in the coset.
At an arbitrary base point the integral monomial in (4.5) need not be
trivial on the split generators.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots Finset
open scoped Classical

variable {n p : ℕ} {x : Marked n} {w : Fin n → ℤ} {a b : S n}
  {C : Fin n → Fin n → Prop}

def centralIndex (w : Fin n → ℤ) (i : Fin n) : ℤ := -(w i / 2)

theorem central_weight (hw : Coset p w) (i : Fin n) :
    w i + 2 * centralIndex w i = (p : ℤ) := by
  unfold centralIndex
  have := hw i
  omega

theorem central_actual (x : Marked n) (u : Bool) (C : Fin n → Fin n → Prop)
    (hw : Coset p w) (a : S n) (i : Fin n) :
    x.actualWeight u C w a (centralIndex w) i = (p : ℤ) + x.delta2 u a C i := by
  rw [actual_apply, central_weight hw]

theorem single_exponent (C : Fin n → Fin n → Prop) (hw : Coset p w) (a b : S n)
    (i : Fin n) (hi : x.partner i = i) :
    x.crossExponent false C w a b (centralIndex w) i = 0 := by
  have he := x.exponent_spec false C w a b hw (centralIndex w) i
  have ha := (x.linear_delta a C i).1
  have hb := (x.linear_delta b C i).1
  rw [hi] at ha hb
  rw [central_actual _ _ _ hw, central_actual _ _ _ hw] at he
  omega

theorem lattice_sign (w : Fin n → ℤ) (i : Fin n) (hi : x.partner i = i) :
    x.latticeChar false w (x.signAt i hi) = (-1 : ℂ) ^ w i := by
  change (∏ j, values (x.signAt i hi) j ^ w j) = _
  rw [prod_eq_single i]
  · simp [values_signAt]
  · intro j _ hj
    simp [values_signAt, hj]
  · simp

theorem sign_square (i : Fin n) (hi : x.partner i = i) : x.signAt i hi ^ 2 = 1 := by
  rw [sq]
  apply torus_ext
  intro j
  change values (x.signAt i hi) j * values (x.signAt i hi) j = 1
  rw [values_signAt]
  split <;> simp

theorem sign_cases (χ : x.torus false →* ℂ) (i : Fin n) (hi : x.partner i = i) :
    χ (x.signAt i hi) = 1 ∨ χ (x.signAt i hi) = -1 := by
  apply sq_eq_one_iff.mp
  rw [← map_pow, sign_square, map_one]

namespace Ordinary

theorem cross_sign (hw : Coset p w) (b : S n)
    (γ : x.Ordinary false (x.baseWeight false C w a)) (i : Fin n) (hi : x.partner i = i) :
    (cross hw b γ).atWeight (arrange b (centralIndex w)) (x.signAt i hi) =
      γ.atWeight (arrange a (centralIndex w)) (x.signAt i hi) := by
  rw [cross_formula hw b γ, MonoidHom.mul_apply, lattice_sign, single_exponent C hw a b i hi,
    zpow_zero, mul_one]

end Ordinary

end BMSZ.Counting.Symmetric.Marked
