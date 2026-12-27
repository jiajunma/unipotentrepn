import CombUnipotent.Theory.GoodUnitaryFairLevi

/-! # The signed basis for an ordered block decomposition -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant.Signature

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

abbrev Axes := Σ i, B.AxisAt i
abbrev Full (pq : Signs) : GroupLabel := (false,pq)

theorem sum_parts : ∑ i, B.part i = pq := by
  unfold part
  rw [← Fin.sum_ofFn,List.ofFn_get,B.total]

theorem size_pos : Fintype.card (Σ i, Fin (B.part i).1) = Fintype.card (Fin pq.1) := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  exact (map_sum (AddMonoidHom.fst ℕ ℕ) B.part Finset.univ).symm.trans
    (congrArg Prod.fst B.sum_parts)

theorem size_neg : Fintype.card (Σ i, Fin (B.part i).2) = Fintype.card (Fin pq.2) := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  exact (map_sum (AddMonoidHom.snd ℕ ℕ) B.part Finset.univ).symm.trans
    (congrArg Prod.snd B.sum_parts)

/-- Gather the positive and negative coordinates separately. -/
def order : B.Axes ≃ Axis (Full pq) :=
  (Equiv.sigmaSumDistrib (fun i ↦ Fin (B.part i).1) (fun i ↦ Fin (B.part i).2)).trans
    (Equiv.sumCongr (Fintype.equivOfCardEq B.size_pos) (Fintype.equivOfCardEq B.size_neg))

theorem order_sign (i : B.Index) (k : B.AxisAt i) :
    Covariant.sign (B.order ⟨i,k⟩) = Covariant.sign k := by
  cases k <;> rfl

def restriction (v : V (Full pq)) (i : B.Index) : V (B.tag i) :=
  fun j ↦ v (B.order ⟨i,j⟩)

theorem form_sum (v w : V (Full pq)) :
    Q (Full pq) v w = ∑ i, Q (B.tag i) (B.restriction v i) (B.restriction w i) := by
  unfold Q
  rw [← Equiv.sum_comp B.order,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [B.order_sign]
    rfl

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
