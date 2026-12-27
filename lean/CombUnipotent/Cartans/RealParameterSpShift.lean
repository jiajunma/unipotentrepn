import CombUnipotent.Cartans.RealParameterSp

/-! # The tensor exponent in symplectic and metaplectic cross action -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}
variable {m : Bool} {e : B ⊕ G ≃ Axis t k A} (d : Roots t k A)
  (v : ParameterFrame m e) (u : CartanSp.Cross B G)

theorem delta_parity (q f : SignedPerm (Axis t k A)) (i : Axis t k A) :
    Even (delta (d q) i) ↔ Even (delta (d f) i) := by
  rcases i with ⟨i,b⟩|((j|r)|a)
  · simpa only [delta,add_zero] using CartanB.Langlands.delta_parity d q f (inl (i,b))
  · exact iff_of_true (delta_compact _ _ _) (delta_compact _ _ _)
  · exact Fin.elim0 r
  · rfl

theorem weight_parity (q : SignedPerm (Axis t k A)) (i : Axis t k A) :
    Even (baseWeight m e d q i) ↔ (halfOf m e q i = false ↔ Even (delta (d q) i)) := by
  unfold baseWeight
  rw [Pi.add_apply,Int.even_add]
  refine iff_congr ?_ Iff.rfl
  unfold Directions.twiceWeight
  rcases Int.units_eq_one_or (unitSign q i) with h|h <;> cases halfOf m e q i <;> norm_num [h]

theorem cross_even (i : Axis t k A) :
    Even (baseWeight m e d (u • v).chart i - baseWeight m e d v.chart i) := by
  rw [Int.even_sub,weight_parity,weight_parity,ParameterFrame.halfOf_eq,ParameterFrame.halfOf_eq,
    delta_parity d _ v.chart]
  rfl

def shift (i : Axis t k A) :=
  (baseWeight m e d (u • v).chart i - baseWeight m e d v.chart i) / 2

theorem shift_eq :
    baseWeight m e d (u • v).chart = baseWeight m e d v.chart + twice (shift d v u) := by
  funext i
  obtain ⟨n,hn⟩ := cross_even d v u i
  rw [Pi.add_apply,twice,shift]
  omega

theorem split_weight (a : A) :
    ((baseWeight m e d v.chart (Frame.axis a)) : ℂ) = 2 * v.weight a := by
  rw [ParameterFrame.weight_eq]
  simp only [baseWeight,Pi.add_apply,Directions.twiceWeight,Frame.axis,
    delta_split,Pi.zero_apply,mul_zero,add_zero]
  have hx (b : Bool) : ((if b then (unitSign v.chart (Frame.axis a)).val else 0 : ℤ) : ℂ) =
      2 * (v.orientation a * (if b then 1/2 else 0)) := by
    cases b <;> simp [unitSign_val,ParameterFrame.orientation]
    ring
  exact hx (halfOf m e v.chart (Frame.axis a))

theorem split_shift (a : A) : shift d v u (Frame.axis a) = v.translation u a := by
  have he := congrArg (fun f : Axis t k A → ℤ ↦ (f (Frame.axis a) : ℂ)) (shift_eq d v u)
  dsimp only [Pi.add_apply,twice] at he
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,split_weight,split_weight] at he
  apply Int.cast_injective (α := ℂ)
  rw [v.translation_eq]
  linear_combination (-1/2 : ℂ) * he

end BMSZ.Counting.CartanSp.Langlands
