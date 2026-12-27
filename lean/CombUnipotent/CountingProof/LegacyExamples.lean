import CombUnipotent.CountingProof.LegacyComparison

/-! # Exact scope of the 27 comparisons in the original example list -/

noncomputable section

namespace BMSZ.Counting.LegacyComparison
open DualPart
open DualPart.Counting.LegacyDictionary (graph)
open LegacySpecial (selected)
open scoped Classical

abbrev Example := DualPart × RootType

/-- The inputs of standalone.run_tests in order. The untagged B data use one label. -/
def examples : List Example :=
  [([1,1],.D), ([3,1],.D), ([3,3],.D), ([5,1],.D), ([5,3],.D), ([5,5],.D),
   ([5,3,1,1],.D), ([7,5,3,1],.D), ([7,7,3,3],.D),
   ([1],.C), ([3],.C), ([5],.C), ([5,3,1],.C), ([5,3,3],.C), ([7,5,3],.C),
   ([2,2],.M), ([4,2],.M), ([4,4],.M), ([6,4],.M), ([6,4,2,2],.M), ([8,6,4,2],.M),
   ([2,2],.Bplus), ([4,2],.Bplus), ([4,4],.Bplus), ([6,4],.Bplus),
   ([6,4,2,2],.Bplus), ([8,6,4,2],.Bplus)]

private def valid (x : Example) : Bool :=
  decide (x.1.Pairwise (· ≥ ·) ∧ (∀ k ∈ x.1, 0 < k) ∧
    (∀ k ∈ x.1, 0 < k → k%2 = (oddRows x.2).toNat) ∧
    (x.2 = .C → x.1.length%2 = 1) ∧ (x.2 = .D → x.1.length%2 = 0))

theorem examples_valid (x : Example) (hx : x ∈ examples) : OrbitInput x.1 x.2 := by
  have hv : examples.all valid = true := by decide
  have ht := List.all_eq_true.mp hv x hx
  rw [valid,decide_eq_true_eq] at ht
  exact ⟨List.sortedGE_iff_pairwise.mpr ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2⟩

/-- Evaluate the primitive test directly on rows already in decreasing order. -/
def primitiveNumber (x : Example) : ℕ :=
  ((List.range x.1.length).filter fun k ↦
    let i := x.2.pairStart k
    let a := x.1.getD (i-1) 0
    let b := x.1.getD i 0
    decide (b < a ∧ (a-b)%2 = 0)).length

theorem primitiveNumber_eq {x : Example} (h : OrbitInput x.1 x.2) :
    primitiveNumber x = (primitivePairs x.1 x.2).card := by
  simp only [primitiveNumber,primitivePairs,row,h.regular,Nat.add_sub_cancel]
  rfl

def direct (x : Example) : Bool := decide ((x.2 ≠ .D ∨ x.1 ≠ []) ∧ primitiveNumber x = 0)

theorem direct_spec {x : Example} (h : OrbitInput x.1 x.2) :
    direct x = true ↔ runTests x.1 x.2 := by
  rw [direct,decide_eq_true_eq,primitiveNumber_eq h,Finset.card_eq_zero,run_tests_iff h]

theorem examples_summary :
    examples.length = 27 ∧ (examples.filter direct).length = 11 ∧
      (examples.filter fun x ↦ !direct x).length = 16 := by decide

theorem package_verification (x : Example) (hx : x ∈ examples) :
    verify (examples_valid x hx) .package :=
  (verify_iff _ _).mpr (.inl (by decide))

end BMSZ.Counting.LegacyComparison
