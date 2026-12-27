import CombUnipotent.MYD.ThetaCoeffInverse
import CombUnipotent.Analysis.IntegralMarkDeleted

/-! # Reading the signs in (9.16) on an actual graded nilpotent -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}

/-- The positive or negative column of the retained row function. -/
def cell (E : ILS) (n : ℕ) (a : ℂ) : ℤ :=
  if a = 1 then (E.markedRows n).1 else (E.markedRows n).2

def signBit (z : ℤ) : ℂ := if z < 0 then -1 else 1

def Fits (C : ClassicalSpace V) (e : Module.End ℂ V) (E : ILS) :=
  ∀ n a, a = 1 ∨ a = -1 → (cell E n a).natAbs = finrank ℂ (C.kernelEndPiece e n a)

theorem signBit_survive {z : ℤ} : signBit z = 1 ↔ 0 ≤ z := by
  unfold signBit
  split <;> norm_num <;> omega

theorem cell_tail (E : ILS) (n : ℕ) (a : ℂ) : cell E.tail n a = cell E (n+1) a := by
  cases E <;> rfl

theorem cell_eq {E F : ILS} (n : ℕ) :
    E.markedRows n = F.markedRows n ↔
      ∀ a, a = 1 ∨ a = -1 → cell E n a = cell F n a := by
  constructor
  · intro h a _
    rw [cell,cell,h]
  · intro h
    apply Prod.ext
    · simpa [cell] using h 1 (.inl rfl)
    · simpa [cell,show (-1:ℂ) ≠ 1 by norm_num] using h (-1) (.inr rfl)

theorem cell_zero (E : ILS) (a : ℂ) :
    cell E 0 a = if a = 1 then (mark E).1 else (mark E).2 := by
  cases E <;> rfl

theorem cell_twist (E : ILS) (j : ℤ) (n : ℕ) (a : ℂ) :
    cell (E.charTwistCM j) n a =
      if j % 2 = 1 ∧ (n+1) % 4 = 2 then -cell E n a else cell E n a := by
  simp only [cell,markedRows,charTwistCM,List.getD,List.getElem?_mapIdx]
  cases E[n]? <;> simp [charTwistCMRow]
  split_ifs <;> simp_all

theorem signBit_twist (E : ILS) (j : ℤ) (n : ℕ) (a : ℂ) (hn : n % 2 = 1)
    (hx : cell E n a ≠ 0) :
    signBit (cell (E.charTwistCM j) n a) =
      ((-1:ℂ)^((n+1)/2))^j * signBit (cell E n a) := by
  simp only [cell_twist,neg_one_pow_eq_ite,Nat.even_iff]
  by_cases h : (n+1)/2 % 2 = 0
  · rw [ite_eq_left h,one_zpow,one_mul,ite_eq_right (by omega)]
  simp only [ite_eq_right h,neg_one_zpow_eq_ite,Int.even_iff]
  unfold signBit
  split_ifs <;> first | omega | simp_all only [one_mul,neg_mul,neg_neg]

theorem cell_rotation (E : ILS) (j : ℤ) (n : ℕ) (a : ℂ) :
    (cell (E.charTwistCM j) n a).natAbs = (cell E n a).natAbs := by
  rw [cell_twist]; split <;> simp

theorem inverse_width (γ : RootType) (w : Signs) (F : ILS) (n : ℕ) (a : ℂ) :
    (cell (inverseTail γ w F) n a).natAbs = (cell F (n+1) a).natAbs := by
  unfold inverseTail
  split
  · rw [cell_tail,cell_rotation]
  · rw [cell_rotation,cell_tail]

theorem Fits.width (hE : Fits D (C.momentRight D f) E)
    (hF : Fits C (C.momentLeft D f) F) (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (ha : a = 1 ∨ a = -1) :
    (cell E n a).natAbs = (cell F (n+1) a).natAbs +
      if n = 0 then finrank ℂ (removed C D f a) else 0 := by
  rw [hE _ _ ha,hF _ _ ha]
  cases n with
  | zero =>
    rw [C.kernelEndPiece_zero_finrank D f hd hf hk,removed,inf_comm,ite_eq_left rfl]
  | succ j => rw [C.kernelEndPiece_finrank D f hd hf hk,ite_eq_right (Nat.succ_ne_zero _),add_zero]

end BMSZ.ClassicalSpace.PolarOrbit
