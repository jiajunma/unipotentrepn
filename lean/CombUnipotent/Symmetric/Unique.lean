import CombUnipotent.Symmetric.Cells

/-! # The unique surviving basal element in each top type A cell -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
variable {n m : ℕ} {a : Index n m}
  {ρ : FDRep ℂ (S n × S m)} {U : Type} [Fintype U]

namespace Cells
variable (D : Cells a ρ)

theorem isotypic (c : D.C) (g : S n × S m) :
    (realize (D.cell c)).character g =
      (D.degree c : ℂ) * ((whole n m).action (D.label c)).character g := by
  rw [(whole n m).expansion,sum_eq_single (D.label c)]
  · rfl
  · intro l _ hn
    rw [show (whole n m).mult (realize (D.cell c)) l = 0 from
      by_contra (hn ∘ D.only_label c l),Nat.cast_zero,zero_mul]
  · simp

theorem simple_degree (c : D.C) (h : (realize (D.cell c)).IsIrreducible) :
    D.degree c = 1 := by
  have hh : D.degree c * D.degree c =
      finrank ℂ ((realize (D.cell c)).IntertwiningMap (realize (D.cell c))) := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_mul,mean_hom]
    conv_rhs =>
      arg 1; ext g
      rw [D.isotypic c g⁻¹,mul_left_comm]
    rw [mean_mul,← mean_hom]
    rfl
  rw [IsIrreducible.finrank_intertwiningMap_self] at hh
  exact Nat.eq_one_of_mul_eq_one_left hh

abbrev Top := {c : D.Level // D.label c.val = a}

def SimpleTop : Prop :=
  ∀ c, D.label c = a → (realize (D.cell c)).IsIrreducible

variable (e : D.Translation U)

theorem local_card (hb : e.basal = D.slice.basal) (ht : D.SimpleTop) (c : D.Level) :
    Nat.card (D.slice.Survivors e c) = if D.label c.val = a then 1 else 0 := by
  rw [D.slice.local_count e hb c,D.at_cell c]
  split
  · next h => exact D.simple_degree c.val (ht _ h)
  rfl

theorem unique (hb : e.basal = D.slice.basal) (ht : D.SimpleTop) (c : D.Top) :
    ∃! u : U, (e.lift u).1 = c.val := by
  have h := D.local_card e hb ht c.val
  rw [ite_eq_left c.prop,Nat.card_eq_one_iff_unique] at h
  obtain ⟨hs,⟨u,hu⟩⟩ := h
  exact ⟨u,hu,fun v hv ↦ congrArg Subtype.val (hs.elim ⟨v,hv⟩ ⟨u,hu⟩)⟩

def topEquiv (hb : e.basal = D.slice.basal) (ht : D.SimpleTop) : U ≃ D.Top :=
  D.slice.indexEquiv e (fun c ↦ by rw [D.local_card e hb ht c]; split_ifs <;> rfl)

end Cells

end BMSZ.Counting.Symmetric
