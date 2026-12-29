import CombUnipotent.Symmetric.MarkedOrdinary

/-!
# The integral correction in the cross action, Counting (4.5)

The permutation o takes a physical eigenline to its abstract letter.
Thus ξ sends an abstract weight to its composite with o, and ξg⁻¹
uses the numbering go. All vectors denoting differentials are doubled.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots

variable {n : ℕ}

/-- Translation of an abstract integral weight to the numbered lines. -/
def arrange (o : S n) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun β := β ∘ o
  invFun β := β ∘ o.symm
  left_inv β := by funext i; simp
  right_inv β := by funext i; simp
  map_add' _ _ := rfl

theorem arrange_mul (g o : S n) (ν : Fin n → ℤ) :
    arrange (g*o) ν = arrange o (arrange g ν) := rfl

variable (x : Marked n) (u : Bool) (C : Fin n → Fin n → Prop) (w : Fin n → ℤ)
  (a b c : S n)

def baseWeight := x.shifted u false a C (arrange a w)

theorem base_apply (i : Fin n) :
    x.baseWeight u C w a i = w (a i) + x.delta2 u a C i := by
  simp [baseWeight, shifted, arrange]

def actualWeight (ν : Fin n → ℤ) := translateWeight (x.baseWeight u C w a) (arrange a ν)

theorem actual_apply (ν : Fin n → ℤ) (i : Fin n) :
    x.actualWeight u C w a ν i = w (a i) + 2 * ν (a i) + x.delta2 u a C i := by
  rw [actualWeight, translateWeight, Pi.add_apply, base_apply]
  exact add_right_comm _ _ _

theorem delta_parity (i : Fin n) : x.delta2 u a C i % 2 = x.delta2 u b C i % 2 := by
  cases u
  · have ha := (x.linear_delta a C i).2
    have hb := (x.linear_delta b C i).2
    split at ha <;> rename_i h
    · rw [ite_eq_left h] at hb
      rw [ha, hb]
    · rw [ite_eq_right h] at hb
      omega
  · have ha := x.unitary_delta a C i
    have hb := x.unitary_delta b C i
    split at ha <;> rename_i h
    · rw [ite_eq_left h] at hb
      exact ha.trans hb.symm
    · rw [ite_eq_right h] at hb
      rw [ha, hb]

variable {p : ℕ}

theorem base_parity (hw : Coset p w) (i : Fin n) :
    x.baseWeight u C w a i % 2 = x.baseWeight u C w b i % 2 := by
  rw [base_apply, base_apply, Int.add_emod, Int.add_emod (w (b i)), hw, hw,
    x.delta_parity u C a b]

def offset (i : Fin n) := (x.baseWeight u C w b i - x.baseWeight u C w a i) / 2

theorem offset_spec (hw : Coset p w) (i : Fin n) :
    2 * x.offset u C w a b i = x.baseWeight u C w b i - x.baseWeight u C w a i := by
  unfold offset
  have := x.base_parity u C w a b hw i
  omega

def crossExponent (ν : Fin n → ℤ) :=
  x.offset u C w a b + arrange b ν - arrange a ν

theorem exponent_spec (hw : Coset p w) (ν : Fin n → ℤ) (i : Fin n) :
    2 * x.crossExponent u C w a b ν i =
      x.actualWeight u C w b ν i - x.actualWeight u C w a ν i := by
  simp only [crossExponent, actualWeight, translateWeight, Pi.sub_apply, Pi.add_apply]
  have := x.offset_spec u C w a b hw i
  omega

theorem offset_self : x.offset u C w a a = 0 := by ext; simp [offset]

theorem offset_add (hw : Coset p w) :
    x.offset u C w a b + x.offset u C w b c = x.offset u C w a c := by
  funext i
  rw [Pi.add_apply]
  have := x.offset_spec u C w a b hw i
  have := x.offset_spec u C w b c hw i
  have := x.offset_spec u C w a c hw i
  omega

theorem exponent_add (hw : Coset p w) (ν : Fin n → ℤ) :
    x.crossExponent u C w a b ν + x.crossExponent u C w b c ν =
      x.crossExponent u C w a c ν := by
  unfold crossExponent
  rw [← x.offset_add u C w a b c hw]
  abel

end BMSZ.Counting.Symmetric.Marked
