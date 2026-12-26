import CombUnipotent.Cell.Residual

/-! # Ordered pairs of horizontal strips in the signed induction -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

abbrev Before (r : ℕ) (Q : Pair) := {P : Pair // Strips r P Q}

def before (r : ℕ) (Q : Pair) (x : Across false r Q.1 Q.2) : Before r Q := by
  have hl := (mem_prior _ _ _ _).mp x.2.2.prop
  have hr := (mem_prior _ _ _ _).mp x.2.1.prop
  refine ⟨(x.2.2.val,x.2.1.val),hl.2,hr.2,?_⟩
  change Q.1.card + Q.2.card = x.2.2.val.card + x.2.1.val.card + r
  omega

def priorEquiv (r : ℕ) (Q : Pair) : Across false r Q.1 Q.2 ≃ Before r Q := by
  refine Equiv.ofBijective (before r Q) ⟨?_,?_⟩
  · rintro ⟨i,⟨u,hu⟩,⟨v,hv⟩⟩ ⟨j,⟨s,hs⟩,⟨t,ht⟩⟩ he
    have he' : (v,u) = (t,s) := congrArg Subtype.val he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    have hij : i = j := Fin.ext ((prior_spec.mp hu).2.symm.trans (prior_spec.mp hs).2)
    subst j
    rfl
  · rintro ⟨P,h⟩
    have hl := Pieri.card_mono h.left
    have hr := Pieri.card_mono h.right
    have ha := h.size
    unfold Bad.rank at ha
    let i : Fin (r+1) := ⟨Q.2.card-P.2.card,by omega⟩
    refine ⟨⟨i,⟨P.2,prior_spec.mpr ⟨h.right,rfl⟩⟩,
      ⟨P.1,prior_spec.mpr ⟨h.left,?_⟩⟩⟩,rfl⟩
    dsimp only [i]
    omega

/-- Indexing multiplicities by a final step and a previous multiplicity
index. No truncation has been applied at this point. -/
def stepIndex (b : Board) (m : ℕ → ℕ) (t : ℕ) (Q : Pair) :
    Fin (multiplicity b m (t+1) Q) ≃
    Σ P : Before (m t) Q, Fin (multiplicity b m t P.val) := by
  let e := acrossEquiv false false (m t) Q.1 Q.2
  refine (stageEquiv false Q.1 Q.2 (source b m t) (.across false) (m t)).trans
    (sigmaCongr (e.symm.trans (priorEquiv (m t) Q)) ?_)
  intro x
  refine finCongr ?_
  obtain ⟨y,rfl⟩ := e.surjective x
  simp only [trans_apply,symm_apply_apply]
  change (source b m t).mult (acrossStage false y).val.left.start
    (acrossStage false y).val.right.start = (source b m t).mult y.2.2.val y.2.1.val
  rw [across_left,across_right]

end

end BMSZ.Counting.Symbols
