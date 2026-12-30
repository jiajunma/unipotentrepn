import CombUnipotent.Howe.SignedSigns
import CombUnipotent.Howe.SymbolSeparation
import Mathlib.Data.Fin.Tuple.Sort

/-! # The full matrix center on multisets of squares of complex parameters -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

def squaredList {r : ℕ} (l : Fin r → ℂ) : Multiset ℂ :=
  List.ofFn fun i ↦ l i ^ 2

theorem squared_match {r : ℕ} {l k : Fin r → ℂ} (h : squaredList l = squaredList k) :
    ∃ σ τ : Equiv.Perm (Fin r), ∀ i, l (σ i) ^ 2 = k (τ i) ^ 2 := by
  let a := fun i ↦ l i ^ 2
  let b := fun i ↦ k i ^ 2
  let : LinearOrder ℂ := linearOrderOfSTO WellOrderingRel
  have e : (List.ofFn a).Perm (List.ofFn b) := Multiset.coe_eq_coe.mp h
  have he : a ∘ Tuple.sort a = b ∘ Tuple.sort b := List.ofFn_injective
    ((((Tuple.sort a).ofFn_comp_perm a).trans e).trans
      ((Tuple.sort b).ofFn_comp_perm b).symm |>.eq_of_pairwise'
        (Tuple.monotone_sort a).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort b).sortedLE_ofFn.pairwise)
  exact ⟨Tuple.sort a,Tuple.sort b,congrFun he⟩

theorem signed_evaluation (hc : classicalSize f n)
    (z : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n)
    {l k : Fin (n/2) → ℂ} (h : squaredList l = squaredList k) :
    matrixCharacter f n l z = matrixCharacter f n k z := by
  obtain ⟨σ,τ,e⟩ := squared_match h
  exact (DFunLike.congr_fun (spectral_permutation hc σ l) z).trans
    ((spectral_signs hc z hz (l ∘ σ) (k ∘ τ) e).trans
      (DFunLike.congr_fun (spectral_permutation hc τ k) z).symm)

theorem square_separates (hc : classicalSize f n)
    (z w : Subalgebra.center ℂ (f.U n))
    (h : ∀ l : Fin (n/2) → ℂ, matrixCharacter f n l z = matrixCharacter f n l w) :
    z = w := by
  apply (matrixRoots f n).canonical_separates
  intro μ
  have e := spectral_all hc μ
  exact e ▸ h (fun i ↦ μ (probe f (first i)))

/-- Extend the evaluation by zero outside the multisets supplied
by parameters of the indicated rank. -/
def squareValue (z : Subalgebra.center ℂ (f.U n)) (s : Multiset ℂ) : ℂ :=
  if h : ∃ l : Fin (n/2) → ℂ, squaredList l = s then matrixCharacter f n h.choose z else 0

theorem squareValue_apply (hc : classicalSize f n)
    (z : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n)
    (l : Fin (n/2) → ℂ) : squareValue z (squaredList l) = matrixCharacter f n l z := by
  have h : ∃ k : Fin (n/2) → ℂ, squaredList k = squaredList l := ⟨l,rfl⟩
  rw [squareValue,dite_eq_left h]
  exact signed_evaluation hc z hz h.choose_spec

theorem squareValue_separates (hc : classicalSize f n)
    (z w : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n)
    (hw : w.val ∈ f.invariants n)
    (h : ∀ l : List ℂ, l.length = n/2 →
      squareValue z (l.map (· ^ 2)) = squareValue w (l.map (· ^ 2))) :
    z = w := by
  apply square_separates hc
  intro l
  have he := h (List.ofFn l) (List.length_ofFn ..)
  rw [← squareValue_apply hc z hz,← squareValue_apply hc w hw]
  simpa only [List.map_ofFn,Function.comp_def,squaredList] using he

end BMSZ.Theory.Paper.JAMS.Family
