import CombUnipotent.Theory.GoodIntegralOscillatorPfRelative

/-! # Principal Pfaffians of the generic skew part, up to the combinatorial factor -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {j n : ℕ}

def inclusion (h : j ≤ n) : Fin j ↪ Fin n where
  toFun x := ⟨x.val,lt_of_lt_of_le x.isLt h⟩
  inj' _ _ h := Fin.ext (congrArg (fun u : Fin n ↦ u.val) h)

theorem initial (h : j ≤ n) (i : Fin n) :
    head j i ↔ i ∈ Set.range (inclusion h) := by
  constructor
  · exact fun hi ↦ ⟨⟨i.val,hi⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact x.isLt

def minor (n j : ℕ) : Poly (Slot (Fin n)) :=
  if h : j ≤ n then raw (lift (inclusion h)) else 0

theorem formula (h : j ≤ n) :
    minor n j = raw (lift (inclusion h)) := by rw [minor,dite_eq_left h]

theorem laws (h : j ≤ n) : Relative (head j) (minor n j) := by
  rw [formula h]
  exact relative _ (initial h)

theorem ne (h : j ≤ n) : minor n j ≠ 0 := by
  rw [formula h]
  exact nonzero _

theorem principal (n : ℕ) : Minors (minor n) :=
  ⟨fun _ h ↦ ne h,fun _ _ h ↦ laws h⟩

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
