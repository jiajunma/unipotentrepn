import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finset.Max

/-! # A uniquely attained sum of maximal total degree
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open scoped Classical

theorem top_summand {I : Type} [Add I] [UniqueSums I] (d : I → ℕ) (hd : ∀ a b, d (a+b) = d a + d b)
  (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) :
  ∃ a ∈ s, ∃ b ∈ t, UniqueAdd s t a b ∧ ∀ i ∈ s, ∀ j ∈ t, d (i+j) ≤ d (a+b) := by
  classical
  obtain ⟨a0, ha0, ha0max⟩ := Finset.exists_max_image s d hs
  obtain ⟨b0, hb0, hb0max⟩ := Finset.exists_max_image t d ht
  have hs' : (s.filter (fun x => d x = d a0)).Nonempty :=
    ⟨a0, Finset.mem_filter.mpr ⟨ha0, rfl⟩⟩
  have ht' : (t.filter (fun x => d x = d b0)).Nonempty :=
    ⟨b0, Finset.mem_filter.mpr ⟨hb0, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hu⟩ :=
    UniqueSums.uniqueAdd_of_nonempty hs' ht'
  have ha_s : a ∈ s := (Finset.mem_filter.mp ha).1
  have hb_t : b ∈ t := (Finset.mem_filter.mp hb).1
  have had : d a = d a0 := (Finset.mem_filter.mp ha).2
  have hbd : d b = d b0 := (Finset.mem_filter.mp hb).2
  have H : ∀ i ∈ s, ∀ j ∈ t, i + j = a + b → i = a ∧ j = b := by
    intro i hi j hj hij
    have hsum : d i + d j = d a + d b := by
      rw [← hd i j, ← hd a b, hij]
    have hdi : d i ≤ d a0 := ha0max i hi
    have hdj : d j ≤ d b0 := hb0max j hj
    have hi_eq : d i = d a0 := by omega
    have hj_eq : d j = d b0 := by omega
    exact hu (Finset.mem_filter.mpr ⟨hi, hi_eq⟩)
        (Finset.mem_filter.mpr ⟨hj, hj_eq⟩) hij
  refine ⟨a, ha_s, b, hb_t, ?_, ?_⟩
  · exact fun _ _ hi hj hij ↦ H _ hi _ hj hij
  · intro i hi j hj
    rw [hd i j, hd a b, had, hbd]
    exact Nat.add_le_add (ha0max i hi) (hb0max j hj)

end BMSZ.Counting.Continuation.AV.Word
