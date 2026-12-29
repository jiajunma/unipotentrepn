import CombUnipotent.Howe.HarishOrder
import CombUnipotent.Theory.JAMSCentrality

/-! # Equality of both evaluations on the invariant center -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

def fixedElement (z : f.invariants n) : Subalgebra.center ℂ (f.U n) :=
  ⟨z.val,fixed_central z.prop⟩

def listValue (z : f.invariants n) : Multiset ℂ → ℂ := squareValue (fixedElement z)

theorem listValue_separates (hc : classicalSize f n) (z w : f.invariants n)
    (h : ∀ l : List ℂ, l.length = n/2 →
      listValue z (l.map (· ^ 2)) = listValue w (l.map (· ^ 2))) : z = w :=
  Subtype.ext (congrArg (fun a : Subalgebra.center ℂ (f.U n) ↦ a.val)
    (squareValue_separates hc (fixedElement z) (fixedElement w) z.prop w.prop h))

theorem listValue_apply (hc : classicalSize f n) (z : f.invariants n) (l : List ℂ)
    (hl : l.length = n/2) :
    listValue z (l.map (· ^ 2)) =
      matrixCharacter f n (fun i ↦ l.getD i.val 0) (fixedElement z) := by
  let k : Fin (n/2) → ℂ := fun i ↦ l.getD i.val 0
  have he : List.ofFn k = l := by
    apply List.ext_getElem (by simp [hl])
    intro i hi hi'
    simp [k,List.getD_eq_getElem?_getD,hi']
  have hs : squaredList k = (l.map (· ^ 2) : Multiset ℂ) := by
    conv => rhs; rw [← he,List.map_ofFn]
    rfl
  rw [← hs]
  exact squareValue_apply hc (fixedElement z) z.prop k

theorem vermaValue_invariant (hc : classicalSize f n) (z : f.invariants n) (l : List ℂ)
    (hl : l.length = n/2) :
    vermaValue (indexWeight f (readingOrder f n) l) z.val = listValue z (l.map (· ^ 2)) := by
  rw [listValue_apply hc z l hl]
  refine (vermaValue_central _ (fixedElement z)).trans ?_
  rcases hc with rfl|⟨rfl,h⟩
  · rfl
  rw [readingOrder,ite_eq_right (by decide),last_spectral h]
  have hc : classicalSize .symplectic n := Or.inr ⟨rfl,h⟩
  let k : Fin (n/2) → ℂ := fun i ↦ l.getD i.val 0
  refine Eq.trans ?_ (DFunLike.congr_fun (spectral_permutation hc Fin.revPerm k) _).symm
  exact spectral_signs hc (fixedElement z) z.prop (fun i ↦ -k i.rev)
    (k ∘ Fin.revPerm) (by intro i; simp)

theorem forward_invariant (hc : classicalSize f n) (l : List ℂ) (hl : l.length = n/2)
    (z : f.invariants n) :
    (matrixEvaluations (readingOrder f n) l hc).forward z.val =
      listValue z (l.map (· ^ 2)) := vermaValue_invariant hc z l hl

theorem backward_invariant (hc : classicalSize f n) (l : List ℂ) (hl : l.length = n/2)
    (z : f.invariants n) :
    (matrixEvaluations (readingOrder f n) l hc).backward z.val =
      listValue z ((l.map Neg.neg).map (· ^ 2)) := by
  change vermaValue _ (f.fullAction n _ z.val) = _
  rw [z.prop,vermaValue_invariant hc z l hl]
  simp [Function.comp_def]

end BMSZ.Theory.Paper.JAMS.Family
