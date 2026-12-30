import CombUnipotent.Theory.JAMSCompactSeries

/-! # The two ordered blocks of the signature matrix -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryFock UnitaryFock.Covariant Family
open scoped ComplexConjugate

/-- The ordered indices exhaust the matrix. Its two diagonal blocks are skew
Hermitian and the opposite off-diagonal blocks are adjoints of each other. -/
def SeriesBlocks (cv : Bool) (z : Signs) {p q : ℕ}
    (a : Fin p → Fin (z.1 + z.2)) (b : Fin q → Fin (z.1 + z.2)) : Prop :=
  (∀ {M : Type} [AddCommMonoid M] (f : Fin (z.1 + z.2) → M),
    ∑ i, f i = (∑ i, f (a i)) + ∑ j, f (b j)) ∧
  ∀ A : Signature.Sq (cv, z), formSkew (cv, z) A →
    (∀ i j, conj (unitaryColumns cv z A (a i) (a j)) = -unitaryColumns cv z A (a j) (a i)) ∧
    (∀ i j, conj (unitaryColumns cv z A (b i) (b j)) = -unitaryColumns cv z A (b j) (b i)) ∧
    ∀ i j, conj (unitaryColumns cv z A (a i) (b j)) = unitaryColumns cv z A (b j) (a i)

end BMSZ.Theory.Paper.JAMS
