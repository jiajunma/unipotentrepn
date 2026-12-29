import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finset.Max

/-! # Unique sums of finite multisets
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open scoped Classical

theorem unique_multiset {I : Type} [DecidableEq I] :
  UniqueSums (Multiset I) := by
  exact UniqueSums.of_injective_addHom Multiset.toFinsupp.toAddMonoidHom.toAddHom
    Multiset.toFinsupp.injective inferInstance

end BMSZ.Counting.Continuation.AV.Word
