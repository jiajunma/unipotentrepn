import CombUnipotent.Analysis.IntegralMarkCharacterFactors

/-! # Orthogonal determinant parities and the two sign columns -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

def weight (E : ILS) (p q n : ℕ) (a : ℂ) : ℕ :=
  if cell E n a = 0 then 0 else if a = 1 then exponent p q n else exponent q p n

theorem zero_width (hE : Fits C x E) (hn : x^l = 0) (h : l ≤ n) (a : ℂ) :
    cell E n a = 0 := by
  have he : ∀ b : ℂ, b = 1 ∨ b = -1 → cell E n b = 0 := by
    intro b hb
    have h' := hE n b hb
    rw [Graded.vacant (pow_eq_zero_of_le h hn)] at h'
    exact Int.natAbs_eq_zero.mp h'
  by_cases ha : a = 1
  · exact he a (.inl ha)
  simpa [cell,ha,show (-1:ℂ) ≠ 1 by norm_num] using he (-1) (.inr rfl)

theorem row_empty (hg : Central C x g) (hE : Fits C x E)
    (ha : a = 1 ∨ a = -1) (hz : cell E n a = 0) :
    row C x g n a = 1 := by
  have he := (hE n a ha).symm.trans (congrArg Int.natAbs hz)
  rw [← hg.det_primitive]
  exact LinearMap.det_eq_one_of_finrank_eq_zero he _

theorem marked_twist (E : ILS) (p q : ℤ) (n : ℕ) :
    (E.twistBD p q).markedRows n = twistBDRow n p q (E.markedRows n) := by
  simp only [markedRows,twistBD,List.getD,List.getElem?_mapIdx]
  cases E[n]? <;> simp [twistBDRow]

theorem cell_formula (E : ILS) (p q n : ℕ) (a : ℂ) (hn : 1 = (-1:ℂ)^n) :
    cell (E.twistBD ((-1)^p) ((-1)^q)) n a =
      (-1:ℤ)^(weight E p q n a) * cell E n a := by
  have hm : n % 2 = 0 := by
    simp only [neg_one_pow_eq_ite,Nat.even_iff] at hn
    split at hn
    · assumption
    norm_num at hn
  have hp : (n+2)/2 = (n+1)/2 + 1 := by omega
  have ho : ¬(n+1)%2 = 0 := by omega
  have he (p q : ℕ) : (-1:ℤ) ^ exponent p q n =
      ((-1:ℤ)^p)^((n+1)/2+1) * ((-1:ℤ)^q)^((n+1)/2) := by
    rw [exponent,hp,pow_add,pow_mul,pow_mul]
  simp only [cell,marked_twist,twistBDRow,ite_eq_right ho,weight]
  by_cases ha : a = 1
  · simp only [ite_eq_left ha]
    split
    · rename_i hz; rw [hz,mul_zero,mul_zero]
    rw [he]
  simp only [ite_eq_right ha]
  split
  · rename_i hz; rw [hz,mul_zero,mul_zero]
  rw [he]

theorem marked_parity (E : ILS) (p q n : ℕ) (a : ℂ) (hn : 1 = (-1:ℂ)^n) :
    signBit (cell (E.twistBD ((-1)^p) ((-1)^q)) n a) =
      signBit (cell E n a) * (-1:ℂ)^(weight E p q n a) := by
  rw [cell_formula E p q n a hn]
  by_cases hz : cell E n a = 0
  · simp [weight,hz]
  rw [neg_one_pow_eq_ite,neg_one_pow_eq_ite]
  split
  · rw [one_mul,mul_one]
  simp only [signBit,neg_one_mul]
  split_ifs <;> first | omega | norm_num

end BMSZ.ClassicalSpace.PolarOrbit.Characters
