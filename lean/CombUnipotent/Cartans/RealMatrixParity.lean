import CombUnipotent.Cartans.RealMatrixSymmetry

/-! # The parity of the dimension detects the zero weight -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

theorem unique_fixed (i j : R.Weight) (hi : R.partner i = i) (hj : R.partner j = j) :
    i = j := Subtype.ext (((R.fixed i).mp hi).trans ((R.fixed j).mp hj).symm)

theorem fixed_card :
    Fintype.card (Function.fixedPoints R.partner) = finrank ℂ V % 2 := by
  have h : (⇑R.partner)^[2^1] = id := by
    funext i
    exact R.partner_sq i
  have hc := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) h
  have hs : Subsingleton (Function.fixedPoints R.partner) :=
    ⟨fun i j ↦ Subtype.ext (R.unique_fixed _ _ i.property j.property)⟩
  have hle := Fintype.card_le_one_iff_subsingleton.mpr hs
  have he : Fintype.card R.Weight = finrank ℂ V := count R.simple
  change Fintype.card R.Weight % 2 = Fintype.card (Function.fixedPoints R.partner) % 2 at hc
  omega

theorem paired (hd : Even (finrank ℂ V)) (i : R.Weight) : R.partner i ≠ i := by
  intro hi
  have hh : 0 < Fintype.card (Function.fixedPoints R.partner) :=
    Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  rw [R.fixed_card,Nat.even_iff.mp hd] at hh
  exact lt_irrefl 0 hh

theorem residual (hd : _root_.Odd (finrank ℂ V)) : ∃! i, R.partner i = i := by
  have hh : 0 < Fintype.card (Function.fixedPoints R.partner) := by
    rw [R.fixed_card,Nat.odd_iff.mp hd]
    decide
  obtain ⟨i,hi⟩ := Fintype.card_pos_iff.mp hh
  exact ⟨i,hi,fun j hj ↦ R.unique_fixed j i hj hi⟩

end Element

end BMSZ.Counting.RealMatrix.Regular
