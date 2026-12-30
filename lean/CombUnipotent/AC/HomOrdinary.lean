import CombUnipotent.AC.HomSignedSource
import CombUnipotent.AC.HomTransfer

/-!
# The second tensor factor and the ordinary tensor convention

Reindexing the small oscillator action by the derivative of conjugation
is equivalent on classes to the same change on the input. In particular
the ordinary central formula has one more negation than the Hom formula.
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

open BMSZ.UnitaryFock.Covariant.Signature

variable {g : GroupLabel} (u : Fin n ≃ Axis g)

theorem reverse_list {a : List ℤ} (ha : a.length = n) (z : Center n) :
    linearChar n a (reverseCenter z) = linearChar n (a.map Neg.neg) z := by
  have h : (a.map Neg.neg).length = n := (List.length_map ..).trans ha
  have e : -(fun i : Fin n ↦ (a.getD i.val 0 : ℂ) / 2) =
      fun i : Fin n ↦ ((a.map Neg.neg).getD i.val 0 : ℂ) / 2 := by
    funext i
    have hi : i.val < a.length := ha.symm ▸ i.isLt
    simp [List.getD_eq_getElem?_getD,hi,neg_div]
  rw [← charAt_list ha,← charAt_list h,reverse_evaluation,e]

theorem ordinary_input {a : List ℤ} (ha : a.length = n)
    (hd : Infinitesimal d (Center n).val (linearChar n a)) :
    Infinitesimal (d.comp (sourceChange u)) (Center n).val
      (linearChar n (a.map Neg.neg)) := by
  intro z m
  change d (Family.linear.fullAction n (signBasis u) (negativeTranspose n z.val)) m = _
  rw [contragredient_center,← reverse_list ha]
  exact hd (reverseCenter z) m

omit [FiniteDimensional ℂ E] in
theorem diagonal_reindex
    (hq : Diagonal ((rightAct b h).comp (sourceChange u)) (weyl h).algebra.val d q) :
    Diagonal (rightAct b h) (weyl h).algebra.val (d.comp (sourceChange u)) q := by
  intro x v m
  have hc := hq (sourceLie u x) v m
  rw [AlgHom.comp_apply,sourceChange_letter,sourceLie_twice] at hc
  rw [AlgHom.comp_apply,sourceChange_letter]
  exact hc

/-- The character formula in the ordinary tensor convention of
`UnitaryLift.Data.Theta.character` on the algebraic classes. -/
theorem ordinary_infinitesimal (e : Family.linear.U N →ₐ[ℂ] End ℂ T)
    (hq : Diagonal ((rightAct b h).comp (sourceChange u)) (weyl h).algebra.val d q)
    (hs : Submodule.span ℂ (Set.range (fun z : V × M ↦ q z.1 z.2)) = ⊤)
    (hev : ∀ i j v m, e (generator i j) (q v m) = q (leftMap b h (generator i j) v) m)
    {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ).map Neg.neg)
    (hd : Infinitesimal d (Center n).val (linearChar n a)) :
    Infinitesimal e (Center N).val (linearChar N c) := by
  refine hom_infinitesimal b h _ q e (diagonal_reindex b h d q u hq) hs hev
    (show (a.map Neg.neg).length = n by simpa only [List.length_map] using ha) hc ?_ (ordinary_input d u ha hd)
  rw [he,Multiset.map_coe]

end BMSZ.AC.TypeA
