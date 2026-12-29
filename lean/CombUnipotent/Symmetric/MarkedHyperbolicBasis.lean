import CombUnipotent.Symmetric.MarkedUnitaryModel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Numbering the signature basis by any prescribed marked involution -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock.Covariant.Signature
open scoped Classical

variable {n : ℕ}

theorem gram_independent {W : Type*} [AddCommGroup W] [Module ℂ W]
    {H : Hermitian W} {x : Marked n} (f : Fin n → W)
    (h : ∀ i j, H.B (f i) (f j) ≠ 0 ↔ i = x.partner j) : LinearIndependent ℂ f := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he := congrArg (H.left (f (x.partner i))) ha
  rw [map_sum, map_zero, Finset.sum_eq_single i] at he
  · rw [map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_right ((h i _).mpr (x.twice i).symm)
  · intro j _ hj
    have hz : H.B (f j) (f (x.partner i)) = 0 := by
      by_contra hh
      exact hj (((h j _).mp hh).trans (x.twice i))
    rw [map_smul]
    exact smul_eq_zero_of_right _ hz
  · simp

namespace Hyperbolic

variable (x : Marked n)

def locate : Slots x.profile ≃ Fin n := x.number.trans x.letters

theorem locate_partner (a : Slots x.profile) :
    x.partner (locate x a) = locate x (other a) := by
  simp only [locate, Equiv.trans_apply, partner_read, number_other]

theorem locate_plus (a : Slots x.profile) : x.plus (locate x a) = a.isRight := by
  simp only [locate, Equiv.trans_apply, plus_read, number_color]

def numbered (i : Fin n) := vector x.profile ((locate x).symm i)

theorem numbered_gram (i j : Fin n) :
    (space x.profile).form.B (numbered x i) (numbered x j) ≠ 0 ↔ i = x.partner j := by
  obtain ⟨a, rfl⟩ := (locate x).surjective i
  obtain ⟨b, rfl⟩ := (locate x).surjective j
  rw [locate_partner, (locate x).injective.eq_iff]
  simp [numbered, gram, entry_ne]

theorem numbered_positive (i : Fin n) :
    0 < (space x.profile).form.val (numbered x i) ↔ x.plus i = true := by
  obtain ⟨a, rfl⟩ := (locate x).surjective i
  simp only [numbered, Equiv.symm_apply_apply, positive, locate_plus]

theorem dimension : Fintype.card (Fin n) = finrank ℂ (V (label x.profile)) := by
  rw [Fintype.card_fin, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  exact x.profile.sig_total.symm

def basis : Basis (Fin n) ℂ (V (label x.profile)) :=
  basisOfLinearIndependentOfCardEqFinrank' (numbered x)
    (gram_independent (x := x) (H := (space x.profile).form) _ (numbered_gram x)) (dimension x)

theorem basis_apply (i : Fin n) : basis x i = numbered x i := by simp [basis]

theorem adapted : x.UnitaryFrame (space x.profile) (basis x) := by
  intro i j
  rw [basis_apply, basis_apply]
  exact numbered_gram x i j

theorem marked : (adapted x).signed = x := by
  refine Marked.ext rfl ?_
  funext i
  have he : (adapted x).signed.plus i = true ↔ x.plus i = true := ((adapted x).signed_plus i).trans (by
    rw [basis_apply]
    exact numbered_positive x i)
  exact Bool.eq_iff_iff.mpr he

end Hyperbolic

end BMSZ.Counting.Symmetric.Marked
