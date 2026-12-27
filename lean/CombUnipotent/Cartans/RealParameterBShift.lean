import CombUnipotent.Cartans.RealParameterB

/-! # The integral correction to the transported real differential in type B -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t s r : ℕ} {A B G : Type} {e : B ⊕ G ≃ Axis t s r A}
  (d : ChoiceOfRoots t s r A) (v : Frame e) (u : IntegralWeyl B G)

theorem delta_parity (q f : SignedPerm (Axis t s r A)) (i : Axis t s r A) :
    Even ((d q).twiceDelta i) ↔ Even ((d f).twiceDelta i) := by
  rcases i with ⟨i,b⟩|(k|a)
  · simp only [Directions.twiceDelta,Int.even_sub,even_two,Even.mul_right,iff_true]
    rcases Int.units_eq_one_or ((d q).pair i) with h|h <;>
      rcases Int.units_eq_one_or ((d f).pair i) with g|g <;> norm_num [h,g]
  · exact iff_of_false ((d q).compact_odd _ _) ((d f).compact_odd _ _)
  · rfl

theorem weight_parity (q : SignedPerm (Axis t s r A)) (i : Axis t s r A) :
    Even (baseWeight e d q i) ↔ (residue e q i = false ↔ Even ((d q).twiceDelta i)) := by
  unfold baseWeight
  rw [Pi.add_apply,Int.even_add]
  refine iff_congr ?_ Iff.rfl
  unfold Directions.twiceWeight
  rcases Int.units_eq_one_or (unitSign q i) with h|h <;> cases residue e q i <;> norm_num [h]

theorem cross_even (i : Axis t s r A) :
    Even (baseWeight e d (u • v).chart i - baseWeight e d v.chart i) := by
  rw [Int.even_sub,weight_parity,weight_parity,Frame.residue_eq,Frame.residue_eq,
    delta_parity d _ v.chart]
  rfl

def shift (i : Axis t s r A) :=
  (baseWeight e d (u • v).chart i - baseWeight e d v.chart i) / 2

theorem shift_eq :
    baseWeight e d (u • v).chart = baseWeight e d v.chart + twice (shift d v u) := by
  funext i
  obtain ⟨n,hn⟩ := cross_even d v u i
  rw [Pi.add_apply,twice,shift]
  omega

theorem split_weight (a : A) :
    ((baseWeight e d v.chart (Frame.axis a)) : ℂ) = 2 * v.weight a := by
  rw [Frame.weight_eq]
  simp only [baseWeight,Pi.add_apply,Directions.twiceWeight,Frame.axis,
    Directions.split_zero,Pi.zero_apply,mul_zero,add_zero,residue,inv_perm,Perm.inv_def,Frame.orientation]
  have hx (b : Bool) : ((if b then (unitSign v.chart (Frame.axis a)).val else 0 : ℤ) : ℂ) =
      2 * (v.orientation a * (if b then 1/2 else 0)) := by
    cases b <;> simp [unitSign_val,Frame.orientation]
    ring
  exact hx (e.symm (v.chart.π.symm (Frame.axis a))).isRight

theorem split_shift (a : A) : shift d v u (Frame.axis a) = v.translation u a := by
  have he := congrArg (fun f : Axis t s r A → ℤ ↦ (f (Frame.axis a) : ℂ)) (shift_eq d v u)
  dsimp only [Pi.add_apply,twice] at he
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,split_weight,split_weight] at he
  apply Int.cast_injective (α := ℂ)
  rw [v.translation_eq]
  linear_combination (-1/2 : ℂ) * he

end BMSZ.Counting.CartanB.Langlands
