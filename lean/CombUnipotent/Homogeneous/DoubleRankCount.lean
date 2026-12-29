import CombUnipotent.Homogeneous.DoubleRankPair

/-! # Counting the two ordinary families at a specified doubled orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

variable (h : Situation b xs E) (hn : 2 ≤ xs.sum)
  (ht : Typed b.dual Z) (hz : HasShape Z (doubledOrbit b xs (cols E).sum))
  (hq : sig Z = sig E + eqPair (kappa b xs.sum (cols E).sum))

include h hn hz in
/-- Every fixed doubled orbit receives the two ordinary
orthogonal contributions prescribed by the induction cycle. -/
theorem bd_count (ho : b = .B ∨ b = .D) :
    ∑ p ∈ signatures b xs.sum, rankUnit (through b xs E p Z) =
      2 * induced b.dual (kappa b xs.sum (cols E).sum) E (point Z) := by
  have hw : SYD.Bundle.BDData b xs E 1 (fun _ _ ↦ 1) := fun _ _ _ _ _ _ ↦ rfl
  have v := SYD.Bundle.orthogonal_sum ho h hw
  dsimp only at v
  rw [Nat.cast_one,one_smul] at v
  have he := congrArg (fun f : SYD.Cycle ↦ f (point Z)) v
  simp only [sum_apply,smul_apply,smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro p hp
  exact (orthogonal_coordinate h hn hz ho (mem_signatures.mp hp).1).symm

include h hn ht hz hq in
/-- Only the total of the two determinant tests enters here.
For a cut the rank weights add to one, while for a naive step
both entries contribute once. -/
theorem cm_count (ho : b = .C ∨ b = .M) :
    (if (cols E).sum = xs.tail.sum then (2 : ℤ) else 1) *
      rankUnit (through b xs E (eqPair (xs.sum / 2)) Z) =
        induced b.dual (kappa b xs.sum (cols E).sum) E (point Z) := by
  have hw : SYD.Bundle.CMData xs E 1 (fun _ ↦ 1) (fun _ ↦ 0) :=
    fun _ _ _ _ ↦ rfl
  have v := SYD.Bundle.symplectic_pair ho h hw
  dsimp only at v
  rw [Nat.cast_one,one_smul] at v
  rw [← v,SYD.Bundle.cm,SYD.Bundle.cm]
  by_cases he : (cols E).sum = xs.tail.sum
  · simp only [ite_eq_left he,Nat.cast_one,one_smul,add_apply,
      paired_naive_coordinate h hn ht hz hq ho he,two_mul]
  simp only [ite_eq_right he,one_mul,SYD.Bundle.cut_add,
    SYD.Bundle.cut_full (hw he),Nat.cast_one,one_smul]
  exact (paired_cut_coordinate h hn ht hz hq ho he).symm

end BMSZ.Homogeneous
