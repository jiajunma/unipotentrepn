import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finset.Max

/-! # A distinct pair cannot give the chosen sum
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open scoped Classical

theorem below_unique {I : Type} [Add I] {s t : Finset I} {a b : I} (hu : UniqueAdd s t a b)
  {i j : I} (hi : i ∈ s) (hj : j ∈ t) (hne : (i,j) ≠ (a,b)) :
  i + j ≠ a + b := by
  intro he
  obtain ⟨h₁, h₂⟩ := hu hi hj he
  exact hne (Prod.ext h₁ h₂)

end BMSZ.Counting.Continuation.AV.Word
