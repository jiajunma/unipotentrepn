import CombUnipotent.CountingProof.QuaternionicFixed

/-! # The first row multiplicities in Construction, Lemma 11.2

The row bound is on the BV dual. We compare row functions, so that terminal
zero pairs in the iterated lift have no effect, including in dimension zero.
-/

namespace Quaternionic

open DualPart
open BMSZ.Orbit (SYD Signs bothEven)
open BMSZ.Orbit.SYD

variable {dp xs : DualPart} {E : SYD}

/-- Even multiplicities of the two signs at row length one. -/
def EvenPairs (N : ℕ) := {z : Signs // bothEven z ∧ z.1 + z.2 = N}

private theorem column_point (hs : HasShape E xs) (hw : xs.length ≤ 1) :
    point E = point [hd E] := by
  have ht := (shape_step.mp (shape_step.mp hs).2).1
  rw [List.tail_eq_nil_iff.mpr hw, BMSZ.Orbit.first_nil] at ht
  exact (point_pad E).symm.trans (point_cons (point_of_no_rows ht) _)

private theorem column_shape {z : Signs} (hw : xs.length ≤ 1) (hz : z.1 + z.2 = xs.sum) :
    HasShape [z] xs := by
  rw [shape_step, List.tail_eq_nil_iff.mpr hw]
  refine ⟨?_, fun _ ↦ rfl⟩
  rw [rows, rows, Nat.add_zero, hz, BMSZ.Orbit.sum_split xs, List.tail_eq_nil_iff.mpr hw,
    List.sum_nil, Nat.add_zero]

variable (h : OrbitInput dp .C) (hw : (bvCols dp .C).length ≤ 1)

include hw in
/-- In one column the first pair is the signature of the original painting. -/
theorem column_C (t : ExtC dp) :
    hd (rowsOfC h t) = t.2.sign ∧ basis (rowsOfC h t) = basis [t.2.sign] := by
  have he := column_point ((fixed_C h).valid t).2 hw
  have hh : hd (rowsOfC h t) = t.2.sign := by
    rw [← (fixed_C h).signature t, (fc_sig_congr he).2]
    simp [sig, fc]
  exact ⟨hh, basis_iff.mpr (he.trans (by rw [hh]))⟩

/-- The map in Lemma 11.2 reads the first entry of the computed diagram. -/
def firstPairC (t : ExtC dp) : EvenPairs (orbitDim dp .C) := by
  obtain ⟨ht, hs⟩ := (fixed_C h).valid t
  refine ⟨hd (rowsOfC h t), ht.head rfl, ?_⟩
  have hr := rows_congr (column_point hs hw)
  have hn := (shape_step.mp hs).1
  rw [← (bvCols_spec h).dimension, BMSZ.Orbit.sum_split, List.tail_eq_nil_iff.mpr hw,
    List.sum_nil, Nat.add_zero, ← hn, hr, rows, rows, Nat.add_zero]

/-- Construction, Lemma 11.2, for all extended C* paintings of the given dual orbit. -/
theorem lemma_11_2 :
    (∀ t : ExtC dp, basis (rowsOfC h t) = basis [t.2.sign]) ∧
      Function.Bijective (firstPairC h hw) := by
  refine ⟨fun t ↦ (column_C h hw t).2, ?_, ?_⟩
  · intro t u he
    have hz : hd (rowsOfC h t) = hd (rowsOfC h u) := congrArg Subtype.val he
    apply (fixed_C h).inj
    change point (rowsOfC h t) = point (rowsOfC h u)
    rw [column_point ((fixed_C h).valid t).2 hw, column_point ((fixed_C h).valid u).2 hw, hz]
  · rintro ⟨z, he, hn⟩
    have ht : Typed .Cstar [z] := ⟨fun _ ↦ he, trivial⟩
    have hs := column_shape hw (hn.trans (bvCols_spec h).dimension.symm)
    obtain ⟨t, hp⟩ := (fixed_C h).onto [z] ht hs
    exact ⟨t, Subtype.ext (point_head hp)⟩

end Quaternionic
