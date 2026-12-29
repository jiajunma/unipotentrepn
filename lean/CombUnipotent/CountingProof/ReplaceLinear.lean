import CombUnipotent.CountingProof.StandardModels
import CombUnipotent.CountingProof.AConditions

/-! # The general linear cases of Counting (6.23)

The original bad block is already split. Use the ranks obtained by the
ambient parity test, even for a real general linear group of odd rank.
In the quaternionic case the conjugate-linear structure itself forces
even complex dimension.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.TypeA Module

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {q : Bool} {xs : DualPart}

theorem LinearData.even (X : LinearData true V) : Even (finrank ℂ V) := by
  have hneg : Intertwines X.J X.J (LinearEquiv.neg ℂ (M := V)).toLinearMap :=
    fun x ↦ map_neg X.J x
  obtain ⟨r, hr, he⟩ := X.square.det_positive (f := LinearEquiv.neg ℂ) hneg
  have hm : (LinearEquiv.neg ℂ (M := V)).toLinearMap = (-1 : ℂ) • LinearMap.id := by
    ext x
    exact (neg_one_smul ℂ x).symm
  rcases Nat.even_or_odd (finrank ℂ V) with h | h
  · exact h
  · rw [hm, LinearMap.det_smul, LinearMap.det_id, mul_one, h.neg_one_pow] at he
    have hh := congrArg Complex.re he
    simp at hh
    linarith

theorem linear_6_23 (X : LinearData q V) (B : LinearData q U) (G : LinearData q W)
    (hd : finrank ℂ U + finrank ℂ W = finrank ℂ V) :
    ∃ e : (U × W) ≃ₗ[ℂ] V, Intertwines (B.product G).J X.J e.toLinearMap :=
  (B.product G).square.equiv X.square (by rw [finrank_prod, hd])

theorem real_blocks (X : LinearData false V) (hd : finrank ℂ V = xs.sum) :
    let b := badRankA xs .AR
    let g := goodRankA xs .AR
    let B := realModel b
    let G := realModel g
    finrank ℂ (RowModel.model .D (b, 0)).V = b ∧
      finrank ℂ (RowModel.model .D (g, 0)).V = g ∧
      ∃ e, Preserves .AR (B.product G) X e := by
  refine ⟨unitary_dimension _, unitary_dimension _, linear_6_23 X _ _ ?_⟩
  rw [unitary_dimension, unitary_dimension, hd, add_comm]
  exact ranks_add xs .AR

theorem quaternionic_blocks (X : LinearData true V) (hd : finrank ℂ V = xs.sum) :
    let b := badRankA xs .AH
    let g := goodRankA xs .AH
    let B := quaternionicModel (b / 2)
    let G := quaternionicModel (g / 2)
    finrank ℂ (RowModel.model .Dstar (b / 2, b / 2)).V = b ∧
      finrank ℂ (RowModel.model .Dstar (g / 2, g / 2)).V = g ∧
      ∃ e, Preserves .AH (B.product G) X e := by
  have hv : xs.sum % 2 = 0 := Nat.even_iff.mp (hd ▸ X.even)
  have ha : AdmissibleA xs.sum .AH := .quaternionic hv
  have hp := ranks_A ha
  simp [hv] at hp
  have hb := quaternionic_dimension (badRankA xs .AH / 2)
  have hg := quaternionic_dimension (goodRankA xs .AH / 2)
  have he := ranks_add xs .AH
  refine ⟨hb.trans (by omega), hg.trans (by omega), linear_6_23 X _ _ ?_⟩
  rw [hb, hg]
  omega

end BMSZ.Counting.Standard
