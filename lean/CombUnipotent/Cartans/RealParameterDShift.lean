import CombUnipotent.Cartans.RealParameterDFamily

/-! # Integral differential correction in type D -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanB (unitSign Directions lattice Split Frame)
variable {t s r n : ℕ} {A B G : Type}
  {e : B ⊕ G ≃ Merged t s r A} (o : Axis t s r A ≃ Fin n) (v : Packet s r e) (u : CartanSp.Cross B G)

open CartanB (unitSign_val)
open CartanB.Langlands.Chamber (paired)
theorem delta_parity (q f : SignedPerm (Axis t s r A)) (i : Axis t s r A) :
    Even (delta o q i) ↔ Even (delta o f i) := by
  rcases i with ⟨i,b⟩|(k|a)
  · rcases Int.units_eq_one_or (paired o q i) with h|h <;>
      rcases Int.units_eq_one_or (paired o f i) with g|g <;> norm_num [delta,h,g]
  · exact iff_of_true (plane_even o q k) (plane_even o f k)
  · rfl

theorem weight_parity (q : SignedPerm (Merged t s r A)) (i : Axis t s r A) :
    Even (base e o q i) ↔ (half e q i = false ↔ Even (delta o (Merge t s r A q) i)) := by
  unfold base
  rw [Pi.add_apply,Int.even_add]
  refine iff_congr ?_ Iff.rfl
  unfold Directions.twiceWeight
  rcases Int.units_eq_one_or (unitSign (Merge t s r A q) i) with h|h <;>
    cases half e q i <;> norm_num [h]

theorem cross_even (i : Axis t s r A) :
    Even (base e o (u • v).chart i - base e o v.chart i) := by
  have hh : half e (u • v).chart i = half e v.chart i := by
    refine ((u • v).raw.halfOf_eq _).trans (v.raw.halfOf_eq _).symm
  rw [Int.even_sub,weight_parity,weight_parity,hh,delta_parity o _ (Merge t s r A v.chart)]

def shift (i : Axis t s r A) :=
  (base e o (u • v).chart i - base e o v.chart i) / 2

theorem shift_eq :
    base e o (u • v).chart = base e o v.chart + twice (shift o v u) := by
  funext i
  obtain ⟨n,hn⟩ := cross_even o v u i
  rw [Pi.add_apply,twice,shift]
  omega

theorem split_weight (a : A) :
    ((base e o v.chart (Frame.axis a)) : ℂ) = 2 * v.raw.weight a := by
  rw [v.raw.weight_eq,base,Pi.add_apply,Directions.twiceWeight,merge_sign]
  have hx (b : Bool) : ((if b then (unitSign v.chart (Frame.axis a)).val else 0 : ℤ) : ℂ) =
      2 * (v.raw.orientation a * (if b then 1/2 else 0)) := by
    cases b <;> simp [unitSign_val,CartanSp.ParameterFrame.orientation]
    ring
  rw [Pi.zero_apply,mul_zero,add_zero,show delta o (Merge t s r A v.chart) (Frame.axis a) = 0 from rfl,add_zero]
  exact hx (half e v.chart (Frame.axis a))

theorem split_shift (a : A) : shift o v u (Frame.axis a) = v.raw.translation u a := by
  have he := congrArg (fun f : Axis t s r A → ℤ ↦ (f (Frame.axis a) : ℂ)) (shift_eq o v u)
  dsimp only [Pi.add_apply,twice] at he
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,split_weight,split_weight] at he
  apply Int.cast_injective (α := ℂ)
  rw [v.raw.translation_eq]
  change _ = (u • v).raw.weight a - _
  linear_combination (-1/2 : ℂ) * he

end BMSZ.Counting.CartanD.Langlands
