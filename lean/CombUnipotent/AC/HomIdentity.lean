import CombUnipotent.AC.HomRestriction
import CombUnipotent.AC.HomOpposite
import CombUnipotent.AC.TransferDiagonal

/-!
# AH5 on one Weyl algebra and its diagonal quotients

One smaller central element works for every realization. Its evaluation
uses the negative parameter. Moving the word through the diagonal quotient
uses the antipode a second time.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock IdealTransfer

variable {n N : ℕ}

/-- The substitution in AH5 holds on the full complex parameter space. -/
theorem hom_central_identity (hn : n ≤ N) (x : Center N) :
    ∃ z : Center n,
      (∀ (s : Fin n → ℂ) (l : Fin N → ℂ),
        (∀ i a, i.val = a.val → l i = -s a) →
        (∀ i, n ≤ i.val → l i = rhoTail N n i.val) → charAt s z = charAt l x) ∧
      ∀ {E V : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
        [AddCommGroup V] [Module ℂ V] {H : ClassicalSpace E}
        (b : Darboux H (Fin N × Fin n)) {ρ : E →ₗ[ℂ] End ℂ V}
        (h : Quantization.CCR H ρ), leftAct b h x.val = rightAct b h z.val := by
  obtain ⟨y,hy⟩ := restrict_center hn (rhoTail N n) x
  refine ⟨reverseCenter y,?_,?_⟩
  · intro s l hl ht
    rw [reverse_evaluation]
    exact (hy l (-s) hl ht).symm
  intro E V _ _ _ _ _ H b ρ h
  exact transfer_restriction b h hn hy

variable {E V M T : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup T] [Module ℂ T] {H : ClassicalSpace E}
  (b : Darboux H (Fin N × Fin n)) {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)
  (d : Family.linear.U n →ₐ[ℂ] End ℂ M) (q : V →ₗ[ℂ] M →ₗ[ℂ] T)

/-- A class in any further quotient, including zero, has the prescribed
central action. No choice of positive chamber is required of the input. -/
theorem hom_central_parameter (hn : n ≤ N)
    (hq : Diagonal (rightAct b h) (weyl h).algebra.val d q)
    {s : Fin n → ℂ} {l : Fin N → ℂ}
    (hd : ∀ y : Center n, ∀ m, d y.val m = charAt s y • m)
    (hl : ∀ i a, i.val = a.val → l i = s a)
    (ht : ∀ i, n ≤ i.val → l i = rhoTail N n i.val)
    (x : Center N) (v : V) (m : M) :
    q (leftMap b h x.val v) m = charAt l x • q v m := by
  obtain ⟨y,hy⟩ := restrict_center hn (rhoTail N n) x
  rw [leftMap,AlgHom.comp_apply,transfer_restriction b h hn hy]
  exact (move_word _ _ _ _ hq y.val v m).trans (by rw [hd,hy l s hl ht,map_smul])

end BMSZ.AC.TypeA
