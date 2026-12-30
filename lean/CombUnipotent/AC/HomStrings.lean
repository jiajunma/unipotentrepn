import CombUnipotent.AC.HomIdentity
import CombUnipotent.Theory.JAMSNeutralStringLists
import CombUnipotent.Theory.JAMSMinorCharacter
import CombUnipotent.Theory.JAMSLinearParameter
import CombUnipotent.Theory.JAMSLinearWeyl

/-!
# The Hom central character in JAMS doubled integral coordinates

Append the extra string in order and then apply the matrix Weyl theorem.
The matching multiset is the only restriction on the order of the output.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock IdealTransfer
open Theory Theory.Paper.JAMS.Family Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock

variable {n N : ℕ} {E V M T : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup T] [Module ℂ T] {H : ClassicalSpace E}
  (b : Darboux H (Fin N × Fin n)) {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)
  (d : Family.linear.U n →ₐ[ℂ] End ℂ M) (q : V →ₗ[ℂ] M →ₗ[ℂ] T)

theorem tail_entry {a : List ℤ} (ha : a.length = n) (i : Fin N) (hi : n ≤ i.val) :
    (((a ++ Neutral.spectrum (N-n)).getD i.val 0 : ℂ) / 2) = rhoTail N n i.val := by
  let j : Fin (N-n) := ⟨i.val-n,by omega⟩
  have e : (a ++ Neutral.spectrum (N-n)).getD i.val 0 =
      (Neutral.spectrum (N-n)).getD j.val 0 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append,ha,
      ite_eq_right (not_lt.mpr hi),j]
  rw [e,neutral_row_term,rhoTail,Family.twiceRho]
  dsimp [j]
  push_cast [Nat.cast_sub hi,Nat.cast_sub (show n ≤ N by omega)]
  ring

theorem integral_coordinates {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ)) :
    n ≤ N ∧ ∃ (l : Fin N → ℂ) (s : Fin n → ℂ),
      linearChar N c = charAt l ∧ linearChar n a = charAt s ∧
      (∀ i j, i.val = j.val → l i = s j) ∧
      (∀ i, n ≤ i.val → l i = rhoTail N n i.val) := by
  let l := a ++ Neutral.spectrum (N-n)
  have hp : c.Perm l := by
    apply Multiset.coe_eq_coe.mp
    rw [he,neutral_row_list,add_comm]
    rfl
  have hl : l.length = N := hp.length_eq.symm.trans hc
  have hn : n ≤ N := by
    rw [← hc,hp.length_eq,List.length_append,ha]
    exact Nat.le_add_right _ _
  have e := (linearChar_eq_iff N c l).mpr (Minimal.positions_of_perm hp hc)
  refine ⟨hn,_,_,e.trans (charAt_list hl).symm,(charAt_list ha).symm,?_,tail_entry ha⟩
  intro i j hij
  have hj : j.val < a.length := ha.symm ▸ j.isLt
  simp only [l,hij,List.getD_eq_getElem?_getD,List.getElem?_append,ite_eq_left hj]

theorem hom_integral_parameter (hq : Diagonal (rightAct b h) (weyl h).algebra.val d q)
    {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ))
    (hd : ∀ y : Center n, ∀ m, d y.val m = linearChar n a y • m)
    (x : Center N) (v : V) (m : M) :
    q (leftMap b h x.val v) m = linearChar N c x • q v m := by
  obtain ⟨hn,l,s,el,es,hp,ht⟩ := integral_coordinates ha hc he
  rw [es] at hd
  rw [el]
  exact hom_central_parameter b h d q hn hq hd hp ht x v m

/-- The extra negation in the ordinary tensor convention fixes the full
half-neutral multiset. This is the parameter of the actual descent. -/
theorem pup_string (t : PUP) (ht : t.shape.colLens ≠ []) :
    (linearValues t.shape.colLens : Multiset ℤ) =
      UnitaryLift.row (t.shape.card - t.descend.shape.card) +
      (linearValues t.descend.shape.colLens : Multiset ℤ) := by
  rw [linearValues_multiset,linearValues_multiset,← UnitaryLift.theta_parameter t ht,
    UnitaryLift.dual_parameter]

theorem hom_pup_parameter (t : PUP) (ht : t.shape.colLens ≠ [])
    (b : Darboux H (Fin t.shape.card × Fin t.descend.shape.card))
    (d : Family.linear.U t.descend.shape.card →ₐ[ℂ] End ℂ M)
    (hq : Diagonal (rightAct b h) (weyl h).algebra.val d q)
    (hd : Family.Killed (linearValues t.descend.shape.colLens) d)
    (x : Center t.shape.card) (v : V) (m : M) :
    q (leftMap b h x.val v) m = linearChar t.shape.card (linearValues t.shape.colLens) x • q v m := by
  have hl (p : PUP) : (linearValues p.shape.colLens).length = p.shape.card :=
    (linearValues_length _).trans (YoungDiagram.sum_colLens_eq_card _)
  exact hom_integral_parameter b h d q hq (hl t.descend) (hl t) (pup_string t ht)
    (linear_killed_central (hl t.descend) hd) x v m

end BMSZ.AC.TypeA
