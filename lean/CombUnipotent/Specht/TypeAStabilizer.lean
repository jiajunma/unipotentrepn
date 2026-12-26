import CombUnipotent.Specht.RowGroup
import CombUnipotent.CountingProof.WeightStabilizer

/-! # The two factors in (7.7), for the chosen dominant infinitesimal character -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Dynkin Paired Sum Diagonal Orbit

variable {I : Type} [Fintype I] {p q : ℕ}

omit [Fintype I] in
theorem fixes_permute (x : I → ℤ) (g : Perm I) :
    permute g ∈ stabilizer x ↔ g ∈ fixPerm x := by
  change Fixes x (permute g) ↔ _
  simp [Fixes,mem_fixPerm]

theorem weight_A (x : I → ℤ) : weightStab A x = (fixPerm x).map permute := by
  ext g
  constructor
  · rintro ⟨⟨π,rfl⟩,h⟩
    exact ⟨π,(fixes_permute x π).mp h,rfl⟩
  · rintro ⟨π,h,rfl⟩
    exact ⟨perm_mem _ _,(fixes_permute x π).mpr h⟩

def unsigned (x : I → ℤ) : weightStab A x ≃* fixPerm x :=
  (MulEquiv.subgroupCongr (weight_A x)).trans
    (Subgroup.equivMapOfInjective _ permute
      (fun _ _ he ↦ congrArg SignedPerm.π he)).symm

def arranged (t : Tableau n P) : Tableau n P := (Tuple.sortDesc (weight t)).trans t

theorem sorted_coset (t : Tableau n P) (hx : Coset p (weight t)) :
    Coset p (ordered (weight t)) := (perm_sends _).coset hx

theorem sorted_group (t : Tableau n P) (hx : Coset p (weight t)) :
    weightStab A (ordered (weight t)) =
      (columnGroup (transposeTableau (rows (arranged t)))).map permute := by
  rw [weight_A,perm_spectrum (sorted_coset t hx) (arranged t) rfl]

def sorted_product (t : Tableau n P) (hx : Coset p (weight t)) :
    weightStab A (ordered (weight t)) ≃* YoungGroup P :=
  (unsigned _).trans (weightProduct (arranged t) (sorted_coset t hx))

/-- W_lambda as an actual product of Young subgroups of the two symmetric groups. -/
theorem eq_7_7 (t : Tableau n P) (u : Tableau m Q)
    (hx : Coset p (weight t)) (hy : Coset q (weight u)) (hne : p ≠ q) :
    weightStab A (Sum.elim (ordered (weight t)) (ordered (weight u))) =
      (((columnGroup (transposeTableau (rows (arranged t)))).map permute).prod
      ((columnGroup (transposeTableau (rows (arranged u)))).map permute)).map blocks := by
  rw [weight_split A (sorted_coset t hx) (sorted_coset u hy) hne]
  simp only [effective,reduceCtorEq,false_and,ite_false,sorted_group t hx,sorted_group u hy]

/-- With the actual X_b,X_g from the unabridged input rows, the factors
are exactly the symmetric groups on the columns of the two original diagrams. -/
def partition_product {xs : DualPart} (hs : xs.SortedGE) (f : Family) (hf : ambient f = A)
    (t : Tableau n (diagram (TypeA.other xs (goodBit xs.sum f)) (TypeA.other_sorted hs _)))
    (u : Tableau m (diagram (parityRows xs (goodBit xs.sum f)) (parityRows_sorted hs _))) :
    weightStab (ambient f) (choose f (weight t) (weight u)) ≃*
      YoungGroup (diagram (TypeA.other xs (goodBit xs.sum f)) (TypeA.other_sorted hs _)) ×
      YoungGroup (diagram (parityRows xs (goodBit xs.sum f)) (parityRows_sorted hs _)) := by
  have hb : badType f = A := by
    cases f with
    | classical s => cases s <;> simp [ambient] at hf
    | _ => rfl
  obtain ⟨hx,hy⟩ := spectrum_split hs xs.sum f t u
  have he : weightStab (ambient f) (Roots.choose f (weight t) (weight u)) =
      weightStab A (Sum.elim (ordered (weight t)) (ordered (weight u))) := by
    rw [Roots.choose,hb,hf]; rfl
  exact (MulEquiv.subgroupCongr he).trans
    ((weightEquiv A (sorted_coset t hx) (sorted_coset u hy) (by omega)).trans
      ((sorted_product t hx).prodCongr (sorted_product u hy)))

end BMSZ.Counting.Labels
