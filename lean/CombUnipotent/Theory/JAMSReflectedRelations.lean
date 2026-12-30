import CombUnipotent.Theory.JAMSOppositeGenerators
import CombUnipotent.Theory.JAMSFormInvariant
import CombUnipotent.Theory.JAMSHighestVector

/-! # Relations of the projected operators on a complex vector space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

/-- The diagonal and opposite brackets and the reversal of the diagonal.
These equations are preserved on invariant subspaces. -/
def ReflectedRelations (f : Family) {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : Fin n → Fin n → Module.End ℂ V) : Prop :=
  (∀ k i j, X k k * X i j - X i j * X k k = projectedWeight k i j • X i j) ∧
  (∀ i j, X i j * X j i - X j i * X i j =
    oppositeFactor f i j • (X i i - X j j)) ∧
  ∀ i, X i.rev i.rev = -X i i

end BMSZ.Theory.Paper.JAMS.Family
